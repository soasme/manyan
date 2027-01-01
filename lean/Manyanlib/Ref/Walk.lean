import Manyanlib.Ref.Sem

/-!
# The walk

`Manyanlib/Ref/Sound.lean` and `Manyanlib/Ref/Mono.lean` both prove that the evaluator, run
over two contexts whose answers are related, gives related answers: the
reference and the definition agree, and a depth and a deeper one refine.
The relation is all that differs, so the walk over the evaluator is
here once, for any relation the evaluator's combinators keep (`Rel`): it
holds of the same result twice, of `>>=` and of one step of `anyOf`.
-/
namespace Manyanlib.Ref

@[simp] theorem undef_eq {α} (why) : (undef why : M α) = .error (.undef why) := rfl
@[simp] theorem unknown_eq {α} (why) : (unknown why : M α) = .error (.unknown why) := rfl

/-- One step of `anyOf`: its head, then the rest's result. -/
def anyStep (a r : M Bool) : M Bool :=
  match a with
  | .ok true => .ok true
  | .ok false => r
  | .error e => match r with
    | .ok true => .ok true
    | .error (.unknown why) => .error (.unknown why)
    | _ => .error e

theorem anyOf_cons (a : M Bool) (l : List (M Bool)) : anyOf (a :: l) = anyStep a (anyOf l) := by
  rcases a with e | ⟨_ | _⟩ <;> rfl

theorem anyOf_of_mem : ∀ {l : List (M Bool)}, .ok true ∈ l → anyOf l = .ok true
  | a :: l, h => by
    rw [anyOf_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · have := anyOf_of_mem h
      rcases a with _ | ⟨_ | _⟩ <;> simp [anyStep, this]

theorem allOf_of_false {l : List (M Bool)} (h : .ok false ∈ l) : allOf l = .ok false := by
  unfold allOf
  rw [anyOf_of_mem (List.mem_map.2 ⟨_, h, rfl⟩)]; rfl

theorem allOfLazy_eq (a : Unit → M Bool) (l : List (Unit → M Bool)) :
    allOfLazy a l = allOf (a () :: l.map (· ())) := by
  suffices ∀ acc, allOfLazy.go a acc l = allOf (a () :: acc.reverse ++ l.map (· ())) by
    simpa [allOfLazy] using this []
  induction l with
  | nil => intro acc; simp [allOfLazy.go]
  | cons t ts ih =>
    intro acc
    unfold allOfLazy.go
    split
    · next h => exact (allOf_of_false (by simp [h])).symm
    · rw [ih]; simp

/-- Two enumerated sets' `=`, as `allOf` of the sizes and the members. -/
theorem Ctx.equal_set (c : Ctx) (x y : List Val) : c.equal (.set x) (.set y) =
    let apart (l : List Val) := allOf ((pairs l).map fun (u, v) => (! ·) <$> c.eq u v)
    allOf ((if x.length == y.length || !(x.all Val.ground && y.all Val.ground) then pure true else do
      if ← apart x then (! ·) <$> apart y else pure true) :: (x.map (c.mem · (.set y))) ++ (y.map (c.mem · (.set x)))) := by
  simp only [Ctx.equal, allOfLazy_eq, List.map_append, List.map_map, Function.comp_def, List.cons_append]

/-- Lists of results related one by one. -/
inductive Pointwise (R : M Bool → M Bool → Prop) : List (M Bool) → List (M Bool) → Prop
  | nil : Pointwise R [] []
  | cons {a b l1 l2} : R a b → Pointwise R l1 l2 → Pointwise R (a :: l1) (b :: l2)

/-- A relation between results that the evaluator's combinators keep. -/
structure Rel where
  R : ∀ {α : Type}, M α → M α → Prop
  refl : ∀ {α} {a : M α}, R a a
  bind : ∀ {α β} {a b : M α} {f g : α → M β}, R a b → (∀ x, R (f x) (g x)) → R (a >>= f) (b >>= g)
  anyStep : ∀ {a b r1 r2 : M Bool}, R a b → R r1 r2 → R (anyStep a r1) (anyStep b r2)
  boolean : ∀ {α} {a b : M α}, R a b → R (Ref.boolean a) (Ref.boolean b)
  soft : ∀ {α} (what : String) {a b : M α}, R a b → R (Ref.soft what a) (Ref.soft what b)
  openBool : ∀ {α} {a b : M α}, R a b → R (Ref.openBool a) (Ref.openBool b)
  bothOpen : ∀ {α β} {a1 a2 b1 b2 : M α} {k1 k2 : α → α → M β}, R a1 a2 → R b1 b2 →
    (∀ x y, R (k1 x y) (k2 x y)) → R (Ref.bothOpen a1 b1 k1) (Ref.bothOpen a2 b2 k2)

namespace Rel
variable (r : Rel)

theorem operand (o) {a b : M Val} (h : r.R a b) : r.R (Ref.operand o a) (Ref.operand o b) := by
  unfold Ref.operand; apply r.openBool; split
  · exact r.soft _ h
  · exact h

theorem predicate (o) {a b : M Val} (h : r.R a b) : r.R (Ref.predicate o a) (Ref.predicate o b) := by
  unfold Ref.predicate; split
  · exact r.boolean h
  · exact h

theorem guard {a b : M Val} (h : r.R a b) : r.R (Ref.guard a) (Ref.guard b) :=
  r.soft _ (r.bind h fun _ => r.refl)

theorem map {α β} {a b : M α} (f : α → β) (h : r.R a b) : r.R (f <$> a) (f <$> b) := by
  have : ∀ (c : M α), f <$> c = c >>= fun x => pure (f x) := fun c => by cases c <;> rfl
  rw [this, this]
  exact r.bind h fun _ => r.refl

theorem ite {α} {p : Prop} [Decidable p] {a b c d : M α} (h1 : r.R a b) (h2 : r.R c d) :
    r.R (if p then a else c) (if p then b else d) := by
  split <;> assumption

theorem mapM {α β} {f g : α → M β} : ∀ {l : List α}, (∀ x ∈ l, r.R (f x) (g x)) →
    r.R (l.mapM f) (l.mapM g)
  | [], _ => r.refl
  | x :: l, h => by
    simp only [List.mapM_cons]
    exact r.bind (h x (.head _)) fun _ => r.bind (mapM fun y hy => h y (.tail _ hy)) fun _ => r.refl

theorem foldlM {α β} {f g : β → α → M β} : ∀ {l : List α} {init : β},
    (∀ acc, ∀ x ∈ l, r.R (f acc x) (g acc x)) → r.R (l.foldlM f init) (l.foldlM g init)
  | [], _, _ => r.refl
  | x :: l, _, h => by
    simp only [List.foldlM_cons]
    exact r.bind (h _ x (.head _)) fun _ => foldlM fun acc y hy => h acc y (.tail _ hy)

theorem filterAuxM {α} {p q : α → M Bool} : ∀ {l acc : List α}, (∀ x ∈ l, r.R (p x) (q x)) →
    r.R (List.filterAuxM p l acc) (List.filterAuxM q l acc)
  | [], _, _ => r.refl
  | x :: l, _, h => by
    simp only [List.filterAuxM]
    exact r.bind (h x (.head _)) fun _ => filterAuxM fun y hy => h y (.tail _ hy)

theorem filterM {α} {p q : α → M Bool} {l : List α} (h : ∀ x ∈ l, r.R (p x) (q x)) :
    r.R (l.filterM p) (l.filterM q) := by
  simp only [List.filterM]
  exact r.bind (r.filterAuxM h) fun _ => r.refl

theorem anyOf : ∀ {l1 l2 : List (M Bool)}, Pointwise r.R l1 l2 → r.R (Ref.anyOf l1) (Ref.anyOf l2)
  | [], [], _ => r.refl
  | _ :: _, _ :: _, .cons hab hl => by
    rw [anyOf_cons, anyOf_cons]; exact r.anyStep hab (anyOf hl)

theorem forall₂_map {α} {f g : α → M Bool} : ∀ {l : List α}, (∀ x ∈ l, r.R (f x) (g x)) →
    Pointwise r.R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: _, h => .cons (h x (.head _)) (forall₂_map fun y hy => h y (.tail _ hy))

theorem pointwise_append : ∀ {a1 a2 b1 b2 : List (M Bool)}, Pointwise r.R a1 a2 →
    Pointwise r.R b1 b2 → Pointwise r.R (a1 ++ b1) (a2 ++ b2)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons h t, hb => .cons h (pointwise_append t hb)

theorem not {a b : M Bool} (h : r.R a b) : r.R ((! ·) <$> a) ((! ·) <$> b) := r.map _ h

theorem allOf {l1 l2 : List (M Bool)} (h : Pointwise r.R l1 l2) : r.R (Ref.allOf l1) (Ref.allOf l2) := by
  unfold Ref.allOf
  apply r.not; apply r.anyOf
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (r.not hab) ih

theorem connective (o) {x1 x2 y1 y2 : M Bool} (hx : r.R x1 x2) (hy : r.R y1 y2) :
    r.R (Ref.connective o x1 y1) (Ref.connective o x2 y2) := by
  unfold Ref.connective
  refine r.boolean ?_
  split
  · exact r.allOf (.cons hx (.cons hy .nil))
  split
  · exact r.anyOf (.cons hx (.cons hy .nil))
  · exact r.anyOf (.cons (r.not hx) (.cons hy .nil))

theorem strictAll {l1 l2 : List (M Bool)} (h : Pointwise r.R l1 l2) :
    r.R (Ref.strictAll l1) (Ref.strictAll l2) := by
  unfold Ref.strictAll
  refine r.bind ?_ fun _ => r.refl
  induction h with
  | nil => exact r.refl
  | cons hab _ ih =>
    simp only [List.mapM_cons]
    exact r.bind hab fun _ => r.bind ih fun _ => r.refl

end Rel

/-- Two oracles whose answers are related where the questions' are. -/
structure ORel (r : Rel) (O1 O2 : Oracle) : Prop where
  all : ∀ m1 m2 p1 p2, (∀ v, r.R (m1 v) (m2 v)) → (∀ v, r.R (p1 v) (p2 v)) →
    r.R (O1.all m1 p1) (O2.all m2 p2)
  same : ∀ a1 a2 b1 b2, (∀ v, r.R (a1 v) (a2 v)) → (∀ v, r.R (b1 v) (b2 v)) →
    r.R (O1.same a1 b1) (O2.same a2 b2)
  finite : ∀ e1 e2 m1 m2, (∀ u v, r.R (e1 u v) (e2 u v)) → (∀ v, r.R (m1 v) (m2 v)) →
    r.R (O1.finite e1 m1) (O2.finite e2 m2)
  card : ∀ e1 e2 m1 m2, (∀ u v, r.R (e1 u v) (e2 u v)) → (∀ v, r.R (m1 v) (m2 v)) →
    r.R (O1.card e1 m1) (O2.card e2 m2)
  choose : ∀ s1 s2 h, (∀ v, r.R (s1 v) (s2 v)) → r.R (O1.choose s1 h) (O2.choose s2 h)
  apart : ∀ why, r.R (O1.apart why) (O2.apart why)

/-- A relation between the states two evaluations are at, which the
evaluator keeps: the same current state, both primed or neither, kept
by a prime, and a variable answers related. Where two related states
differ, the first is unfinished (`Ctx.unfinished`), and `r` relates
`unknown` to anything. `Eq` is one (`SRel.eq`), `St.Ext` another
(`Manyanlib/Ref/Ext.lean`). -/
structure SRel (r : Rel) (vars : List String) (E : St → St → Prop) : Prop where
  refl : ∀ σ, E σ σ
  cur : ∀ {σ1 σ2}, E σ1 σ2 → σ1.cur = σ2.cur
  primed : ∀ {σ1 σ2}, E σ1 σ2 → σ1.primed = σ2.primed
  prime : ∀ {σ1 σ2}, E σ1 σ2 → E (.mk σ1.cur σ1.nxt true) (.mk σ2.cur σ2.nxt true)
  var : ∀ {σ1 σ2}, E σ1 σ2 → ∀ x, r.R (Ctx.var σ1 x) (Ctx.var σ2 x)
  whole : ∀ {σ1 σ2}, E σ1 σ2 → σ1 = σ2 ∨
    (σ1.nxt.any fun t => vars.any fun y => (t.lookup y).isNone) ∧ ∀ {α} why (b : M α), r.R (.error (.unknown why)) b

theorem SRel.eq (r : Rel) (vars) : SRel r vars Eq where
  refl _ := rfl
  cur h := h ▸ rfl
  primed h := h ▸ rfl
  prime h := h ▸ rfl
  var h _ := h ▸ r.refl
  whole h := .inl h

/-- The current state, with any next state. -/
theorem SRel.at_cur {r vars E} (hS : SRel r vars E) {σ1 σ2} (h : E σ1 σ2) (nxt p) :
    E (.mk σ1.cur nxt p) (.mk σ2.cur nxt p) := by
  rw [hS.cur h]; exact hS.refl _

/-- Whether an expression is of constant level depends on the world alone. -/
theorem Ctx.constLevel_w {c1 c2 : Ctx} (hw : c1.w = c2.w) : c1.constLevel = c2.constLevel := by
  have l : c1.lookup = c2.lookup := by funext ρ x; unfold Ctx.lookup; rw [hw]
  have a : c1.arg = c2.arg := by funext ρ e; unfold Ctx.arg; rw [hw]
  funext n
  induction n with
  | zero => funext ρ e; cases e <;> rfl
  | succ n ih => funext ρ e; cases e <;> simp only [Ctx.constLevel, l, a, hw, ih]

/-- Whether an expression is of constant level depends on the definitions and variables alone. -/
theorem Ctx.constLevel_defs {c1 c2 : Ctx} (hd : c1.w.defs = c2.w.defs) (hv : c1.w.vars = c2.w.vars) : c1.constLevel = c2.constLevel := by
  have l : c1.lookup = c2.lookup := by funext ρ x; unfold Ctx.lookup; rw [hd]
  have a : c1.arg = c2.arg := by funext ρ e; unfold Ctx.arg; rw [hd]
  funext n
  induction n with
  | zero => funext ρ e; cases e <;> rfl
  | succ n ih => funext ρ e; cases e <;> simp only [Ctx.constLevel, l, a, hd, hv, ih]

/-- Two worlds the evaluator reads alike: the same definitions and
variables, and for `ENABLED` the same universe and answer, or the first
has neither and `r` takes its `unknown` for any answer (so the first
evaluates only where the second does). -/
structure WRel (r : Rel) (w1 w2 : World) : Prop where
  defs : w1.defs = w2.defs
  vars : w1.vars = w2.vars
  enabled : (w1.states = w2.states ∧ w1.enabled = w2.enabled ∧ w1.cdot = w2.cdot) ∨
    (w1.states = none ∧ w1.enabled = none ∧ w1.cdot = none ∧ ∀ {α : Type} (why : String) (b : M α), r.R (.error (.unknown why)) b)

theorem WRel.refl (r : Rel) (w : World) : WRel r w w := ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

/-- Two contexts: worlds read alike, related oracles, and related answers
at related states. -/
structure CRel (r : Rel) (E : St → St → Prop) (c1 c2 : Ctx) : Prop where
  w : WRel r c1.w c2.w
  S : SRel r c1.w.vars E
  O : ORel r c1.O c2.O
  ev : ∀ σ1 σ2, E σ1 σ2 → ∀ ρ e, r.R (c1.ev σ1 ρ e) (c2.ev σ2 ρ e)
  mem : ∀ a b, r.R (c1.mem a b) (c2.mem a b)
  eq : ∀ a b, r.R (c1.eq a b) (c2.eq a b)
  app : ∀ a b, r.R (c1.app a b) (c2.app a b)

/-- One step of the walk: the same code over related contexts. -/
syntax "walk_step" : tactic
syntax "walk" : tactic
macro_rules | `(tactic| walk) => `(tactic| repeat' walk_step)
macro_rules | `(tactic| walk_step) => `(tactic| first | split | with_reducible first
  | exact (Rel.refl _)
  | exact (‹CRel _ _ _ _›).ev _ _ ((‹CRel _ _ _ _›).S.refl _) _ _
  | exact (‹CRel _ _ _ _›).ev _ _ ‹_› _ _
  | exact (‹CRel _ _ _ _›).ev _ _ ((‹CRel _ _ _ _›).S.prime ‹_›) _ _
  | exact (‹CRel _ _ _ _›).ev _ _ ((‹CRel _ _ _ _›).S.at_cur ‹_› _ _) _ _
  | exact (‹CRel _ _ _ _›).S.var ‹_› _
  | (rw [(‹CRel _ _ _ _›).S.cur ‹_›]; exact Rel.refl _)
  | exact (‹CRel _ _ _ _›).mem _ _
  | exact (‹CRel _ _ _ _›).eq _ _
  | exact (‹CRel _ _ _ _›).app _ _
  | (apply (Rel.bind _); intro _)
  | (apply (Rel.bind _))
  | apply (Rel.map _)
  | apply (Rel.ite _)
  | (apply (Rel.mapM _); intro _ _)
  | (apply (Rel.filterM _); intro _ _)
  | (apply (Rel.foldlM _); intro _ _ _)
  | apply (Rel.anyOf _)
  | apply (Rel.allOf _)
  | apply (Rel.boolean _)
  | apply (Rel.soft _ _ _)
  | apply (Rel.openBool _ _)
  | (apply (Rel.bothOpen _) <;> try intro _ _)
  | apply (Rel.guard _ _)
  | apply (Rel.predicate _ _ _)
  | apply (Rel.operand _ _)
  | apply (Rel.strictAll _)
  | apply (Rel.connective _ _)
  | exact Pointwise.nil
  | apply Pointwise.cons
  | apply (Rel.pointwise_append _)
  | (apply (Rel.forall₂_map _); intro _ _)
  | (apply (‹CRel _ _ _ _›).O.choose; intro _)
  | exact (‹CRel _ _ _ _›).O.apart _
  | (apply (‹CRel _ _ _ _›).O.same <;> intro _)
  | exact (‹CRel _ _ _ _›).O.card _ _ _ _ (fun _ _ => (‹CRel _ _ _ _›).eq _ _) (fun _ => (‹CRel _ _ _ _›).mem _ _)
  | exact (‹CRel _ _ _ _›).O.finite _ _ _ _ (fun _ _ => (‹CRel _ _ _ _›).eq _ _) (fun _ => (‹CRel _ _ _ _›).mem _ _)
  | (intro _; skip))

namespace Ctx
variable {r : Rel} {E : St → St → Prop} {c1 c2 : Ctx} (h : CRel r E c1 c2)
include h

theorem lookup_eq : c1.lookup = c2.lookup := by
  funext ρ x; unfold Ctx.lookup; rw [h.w.defs]

theorem unbind_eq : c1.unbind = c2.unbind := by
  funext ρ b x s body; unfold Ctx.unbind; rw [lookup_eq h, h.w.vars]

theorem arg_eq : c1.arg = c2.arg := by
  funext ρ e; unfold Ctx.arg; rw [h.w.defs]

theorem whole_rel {α} {σ1 σ2} (hσ : E σ1 σ2) (why) {k1 k2 : St → M α} (hk : ∀ σ, r.R (k1 σ) (k2 σ)) :
    r.R (c1.whole σ1 why k1) (c2.whole σ2 why k2) := by
  rcases h.S.whole hσ with rfl | ⟨hu, hr⟩
  · unfold Ctx.whole Ctx.unfinished; rw [h.w.vars]; exact r.ite r.refl (hk _)
  · unfold Ctx.whole; rw [ite_eq_left (show c1.unfinished σ1 = true from hu)]; exact hr _ _

theorem distinct_rel (vs) : r.R (c1.distinct vs) (c2.distinct vs) := by
  unfold Ctx.distinct
  apply r.foldlM; intro out v _
  apply r.bind (r.soft _ (r.anyOf (r.forall₂_map fun y _ => h.eq v y))); intro _; exact r.refl

theorem funSet_rel (A B) : r.R (c1.funSet A B) (c2.funSet A B) := by
  unfold Ctx.funSet
  apply r.ite r.refl
  split
  all_goals first | exact r.refl | (apply r.bind (distinct_rel h _); intro _; exact r.refl)

theorem mkSet_rel (vs) : r.R (c1.mkSet vs) (c2.mkSet vs) := by
  unfold Ctx.mkSet
  apply r.ite r.refl
  apply r.map; exact distinct_rel h vs

theorem mkFcn_rel (g) : r.R (c1.mkFcn g) (c2.mkFcn g) := by
  unfold Ctx.mkFcn
  apply r.map; apply r.foldlM; intro out kv _
  apply r.bind (r.anyOf (r.forall₂_map fun y _ => h.eq _ _)); intro _; exact r.refl

theorem all_rel (S) {p1 p2 : Val → M Bool} (hp : ∀ v, r.R (p1 v) (p2 v)) :
    r.R (c1.all S p1) (c2.all S p2) := by
  unfold Ctx.all
  split
  · apply r.strictAll; apply r.forall₂_map; intro v _; exact hp v
  all_goals first
    | exact r.refl
    | exact h.O.all _ _ _ _ (fun v => h.mem _ _) hp

theorem any_rel (S) {p1 p2 : Val → M Bool} (hp : ∀ v, r.R (p1 v) (p2 v)) :
    r.R (c1.any S p1) (c2.any S p2) :=
  r.map _ (all_rel h S fun v => r.map _ (hp v))

theorem subseteq_rel (A B) : r.R (c1.subseteq A B) (c2.subseteq A B) :=
  all_rel h A fun v => h.mem v B

theorem notFcn_rel (v) : r.R (c1.notFcn v) (c2.notFcn v) := by
  unfold Ctx.notFcn; split
  · split
    · exact r.refl
    · exact h.O.apart _
  · split
    · exact r.refl
    · dsimp only; split
      · exact r.soft _ (h.O.apart _)
      · exact h.O.apart _

theorem kinds_rel (a b) : r.R (c1.kinds a b) (c2.kinds a b) := by
  unfold Ctx.kinds; split
  · exact r.refl
  · dsimp only; split
    · exact r.soft _ (h.O.apart _)
    · exact h.O.apart _

theorem update_rel {σ1 σ2} (hσ : E σ1 σ2) (ρ) : ∀ f path e, r.R (c1.update σ1 ρ f path e) (c2.update σ2 ρ f path e)
  | f, [], e => by unfold Ctx.update; walk
  | f, k :: path, e => by
    unfold Ctx.update
    split
    · apply r.map; apply r.mapM; intro _ _
      apply r.bind (h.eq _ _); intro b
      apply r.ite
      · exact r.bind (update_rel hσ ρ _ path e) fun _ => r.refl
      · exact r.refl
    · apply r.ite r.refl
      apply r.bind (h.mem _ _); intro b
      apply r.ite r.refl
      apply r.bind (h.app _ _); intro _
      exact r.bind (update_rel hσ ρ _ path e) fun _ => r.refl
    · exact r.refl

end Ctx

macro_rules | `(tactic| walk_step) => `(tactic| with_reducible first
  | exact Ctx.mkSet_rel ‹CRel _ _ _ _› _
  | exact Ctx.distinct_rel ‹CRel _ _ _ _› _
  | exact Ctx.funSet_rel ‹CRel _ _ _ _› _ _
  | exact Ctx.mkFcn_rel ‹CRel _ _ _ _› _
  | exact Ctx.subseteq_rel ‹CRel _ _ _ _› _ _
  | exact Ctx.notFcn_rel ‹CRel _ _ _ _› _
  | exact Ctx.kinds_rel ‹CRel _ _ _ _› _ _
  | (apply Ctx.all_rel ‹CRel _ _ _ _›; intro _)
  | (apply Ctx.any_rel ‹CRel _ _ _ _›; intro _)
  | (apply Ctx.whole_rel ‹CRel _ _ _ _› ‹_›; intro _))

namespace Ctx
variable {r : Rel} {E : St → St → Prop} {c1 c2 : Ctx} (h : CRel r E c1 c2)
include h

theorem force_rel (v) : r.R (c1.force v) (c2.force v) := by
  unfold Ctx.force; walk

end Ctx

macro_rules | `(tactic| walk_step) => `(tactic| exact Ctx.force_rel ‹CRel _ _ _ _› _)

namespace Ctx
variable {r : Rel} {E : St → St → Prop} {c1 c2 : Ctx} (h : CRel r E c1 c2)
include h

theorem binder_rel {σ1 σ2} (hσ : E σ1 σ2) (ρ b x S body) :
    r.R (c1.binder σ1 ρ b x S body) (c2.binder σ2 ρ b x S body) := by
  unfold Ctx.binder
  cases b <;> dsimp only <;> (try rw [← h.S.primed hσ, ← h.S.cur hσ]) <;> walk

theorem strict1_rel (o S) : r.R (c1.strict1 o S) (c2.strict1 o S) := by
  unfold Ctx.strict1; walk

theorem strict2_rel (o A B) : r.R (c1.strict2 o A B) (c2.strict2 o A B) := by
  unfold Ctx.strict2; walk

theorem strict_rel (o vs) : r.R (c1.strict o vs) (c2.strict o vs) := by
  unfold Ctx.strict
  split
  all_goals first
    | exact mkSet_rel h _
    | exact strict1_rel h _ _
    | exact strict2_rel h _ _ _
    | (simp only [mapRange_eq]; walk; done)
    | walk

theorem unchanged_rel {σ1 σ2} (hσ : E σ1 σ2) (ρ e) : r.R (c1.unchanged σ1 ρ e) (c2.unchanged σ2 ρ e) := by
  unfold Ctx.unchanged; rw [← h.S.primed hσ, Ctx.constLevel_defs h.w.defs h.w.vars]; walk

theorem lookupIn_rel (a) : ∀ g, r.R (c1.lookupIn a g) (c2.lookupIn a g)
  | [] => r.refl
  | _ :: g => by unfold Ctx.lookupIn; apply r.bind (h.eq _ _); intro _; exact r.ite r.refl (lookupIn_rel a g)

end Ctx

macro_rules | `(tactic| walk_step) => `(tactic| with_reducible first
  | exact Ctx.strict_rel ‹CRel _ _ _ _› _ _
  | exact Ctx.binder_rel ‹CRel _ _ _ _› ‹_› _ _ _ _ _
  | exact Ctx.update_rel ‹CRel _ _ _ _› ‹_› _ _ _ _
  | exact Ctx.unchanged_rel ‹CRel _ _ _ _› ‹_› _ _
  | exact Ctx.lookupIn_rel ‹CRel _ _ _ _› _ _)

namespace Ctx
variable {r : Rel} {E : St → St → Prop} {c1 c2 : Ctx} (h : CRel r E c1 c2)
include h

theorem op_rel {σ1 σ2} (hσ : E σ1 σ2) (ρ o args) : r.R (c1.op σ1 ρ o args) (c2.op σ2 ρ o args) := by
  unfold Ctx.op Ctx.op.strictOp Ctx.cdot
  rw [lookup_eq h, arg_eq h, ← h.S.primed hσ]
  try rw [h.w.defs]
  try rw [h.w.vars]
  rcases h.w.enabled with ⟨hs, he, hc⟩ | ⟨hs, he, hc, hu⟩
  · try rw [hs]
    try rw [he]
    try rw [hc]
    walk
  · rw [hs, he, hc]
    dsimp only
    walk
    all_goals exact hu _ _

theorem eval_rel {σ1 σ2} (hσ : E σ1 σ2) (ρ e) : r.R (c1.eval σ1 ρ e) (c2.eval σ2 ρ e) := by
  unfold Ctx.eval
  rw [lookup_eq h]
  simp only [unbind_eq h]
  try rw [h.w.defs]
  try rw [h.w.vars]
  cases e <;> dsimp only
  all_goals first
    | exact op_rel h hσ _ _ _
    | walk

theorem member_rel (v S) : r.R (c1.member v S) (c2.member v S) := by
  unfold Ctx.member; walk

theorem equal_rel (a b) : r.R (c1.equal a b) (c2.equal a b) := by
  unfold Ctx.equal; simp only [allOfLazy_eq, List.map_append, List.map_map, Function.comp_def]; walk

theorem apply_rel (f a) : r.R (c1.apply f a) (c2.apply f a) := by
  unfold Ctx.apply; walk

end Ctx

theorem tie_w {O w n} : (tie O w n).w = w := by cases n <;> rfl

/-- Depths whose answers are related give related answers one level deeper. -/
theorem CRel.succ {r : Rel} {E} {O1 O2 w n1 n2} (h : CRel r E (tie O1 w n1) (tie O2 w n2))
    (hO : ORel r O1 O2) : CRel r E (tie O1 w (n1 + 1)) (tie O2 w (n2 + 1)) :=
  ⟨WRel.refl r w, (tie_w (O := O1) (w := w) (n := n1)) ▸ h.S, hO, fun _ _ hσ ρ e => r.map _ (Ctx.eval_rel h hσ ρ e), Ctx.member_rel h,
   Ctx.equal_rel h, Ctx.apply_rel h⟩

/-- Depths whose answers are related, in worlds read alike, give related
answers one level deeper. -/
theorem CRel.succ_world {r : Rel} {E} {O1 O2 w1 w2 n1 n2} (h : CRel r E (tie O1 w1 n1) (tie O2 w2 n2))
    (hO : ORel r O1 O2) : CRel r E (tie O1 w1 (n1 + 1)) (tie O2 w2 (n2 + 1)) :=
  ⟨(tie_w (O := O1) (w := w1) (n := n1)) ▸ (tie_w (O := O2) (w := w2) (n := n2)) ▸ h.w,
   (tie_w (O := O1) (w := w1) (n := n1)) ▸ h.S, hO, fun _ _ hσ ρ e => r.map _ (Ctx.eval_rel h hσ ρ e), Ctx.member_rel h,
   Ctx.equal_rel h, Ctx.apply_rel h⟩

end Manyanlib.Ref
