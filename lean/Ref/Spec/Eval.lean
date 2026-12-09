import Ref.Spec.Equal
import Ref.Spec.Den
import Ref.Canon
import Ref.Fragment

/-!
# Ref's evaluator, in every model

Where ref's evaluator gives a value of an expression of a fragment
(`Core`), every model of TLAPS's axioms gives the expression, as `den`
means it, that value (`ev_sound`). The fragment: literals, `BOOLEAN`,
names bound to values, `IF`, `~`, `/\`, `\/`, `=>`, `<=>`, `=`, `#`,
`\in`, `\notin`, `{...}`, `<<...>>`, `a..b`, `DOMAIN`, `f[a]`, `+`, `-`,
`*`, `<`, `<=`, `>`, `>=`, unary `-`, and `\A`, `\E` over a set. A value stands for an element (`Rep`)
where nothing in it is kept unevaluated and its functions map no element
twice; the evaluator's order is the same element (`canon_sound`).
-/
namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U}

theorem inj_of_nodup_map {α β} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: l, n, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (by rw [e]; exact List.mem_map_of_mem hb') n.1
    · exact absurd (by rw [← e]; exact List.mem_map_of_mem ha') n.1
    · exact inj_of_nodup_map n.2 ha' hb' e

variable (h : M.Axioms)
include h

theorem canon_sound_n : ∀ n (v : Val), sizeOf v < n → Ground v → M.Wf ι v →
    M.Wf ι v.canon ∧ M.ofVal ι v.canon = M.ofVal ι v
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, v, hn, g, w => by
    cases g with
    | bool | int | str | model => unfold Val.canon; exact ⟨w, rfl⟩
    | set hl =>
      rename_i l
      have ih : ∀ a ∈ l, M.Wf ι a.canon ∧ M.ofVal ι a.canon = M.ofVal ι a := fun a ha =>
        canon_sound_n n a (by have := size_set ha; omega) (hl a ha) (wf_set.1 w a ha)
      rw [canon_set]
      have mem : ∀ b ∈ sortBy Val.code (l.attach.map fun ⟨a, _⟩ => a.canon), ∃ a ∈ l, b = a.canon :=
        fun b hb => by
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := List.mem_map.1 (mem_sortBy _ hb); exact ⟨a, ha, rfl⟩
      refine ⟨wf_set.2 fun b hb => ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := mem b hb; exact (ih a ha).1
      rw [ofVal_set, ofVal_set, enum_eq_iff h]
      intro z; simp only [List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨a, ha, rfl⟩ := mem b hb
        exact ⟨a, ha, (ih a ha).2.symm⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨b, hb, e⟩ := sortBy_complete Val.code
          (List.mem_map.2 ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩ :
            a.canon ∈ l.attach.map fun ⟨a, _⟩ => a.canon)
        obtain ⟨a', ha', rfl⟩ := mem b hb
        have := code_inj (ground_canon _ (ground_of_Ground (hl a' ha')))
          (ground_canon _ (ground_of_Ground (hl a ha))) e
        exact ⟨_, hb, by rw [this, (ih a ha).2]⟩
    | fcn hk hv hf =>
      rename_i g
      have ih1 : ∀ p ∈ g, M.Wf ι p.1.canon ∧ M.ofVal ι p.1.canon = M.ofVal ι p.1 := fun p hp =>
        canon_sound_n n p.1 (by have := size_fst hp; omega) (hk p hp) ((wf_fcn.1 w).1 p hp).1
      have ih2 : ∀ p ∈ g, M.Wf ι p.2.canon ∧ M.ofVal ι p.2.canon = M.ofVal ι p.2 := fun p hp =>
        canon_sound_n n p.2 (by have := size_snd hp; omega) (hv p hp) ((wf_fcn.1 w).1 p hp).2
      have nd := (wf_fcn.1 w).2
      rw [canon_fcn]
      generalize hg' : sortBy (·.1.code) (g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon)) = g'
      have mem : ∀ q ∈ g', ∃ p ∈ g, q = (p.1.canon, p.2.canon) := fun q hq => by
        rw [← hg'] at hq
        obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.1 (mem_sortBy _ hq); exact ⟨p, hp, rfl⟩
      -- each pair of `g`'s is in `g'`, in order
      have comp : ∀ p ∈ g, (p.1.canon, p.2.canon) ∈ g' := fun p hp => by
        obtain ⟨q, hq, e⟩ := sortBy_complete (·.1.code)
          (List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩ :
            (p.1.canon, p.2.canon) ∈ g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon))
        rw [hg'] at hq
        obtain ⟨p', hp', rfl⟩ := mem q hq
        have e1 := code_inj (ground_canon _ (ground_of_Ground (hk p' hp')))
          (ground_canon _ (ground_of_Ground (hk p hp))) e
        have : p' = p := inj_of_nodup_map nd hp' hp (by
          rw [← (ih1 p' hp').2, ← (ih1 p hp).2, e1])
        subst this; exact hq
      have nd' : (g'.map fun q => M.ofVal ι q.1).Nodup := by
        have ps := pairwise_sortBy (·.1.code) (g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon))
        rw [hg'] at ps
        refine List.pairwise_map.2 (ps.imp_of_mem fun {q1 q2} hq1 hq2 bef e => ?_)
        obtain ⟨p1, hp1, rfl⟩ := mem q1 hq1
        obtain ⟨p2, hp2, rfl⟩ := mem q2 hq2
        have : p1 = p2 := inj_of_nodup_map nd hp1 hp2 (by
          dsimp only at e ⊢; rw [← (ih1 p1 hp1).2, ← (ih1 p2 hp2).2, e])
        subst this
        exact List.lt_irrefl _ (lt_of_before (ground_canon _ (ground_of_Ground (hk p1 hp1))) bef)
      refine ⟨wf_fcn.2 ⟨fun q hq => ?_, nd'⟩, ?_⟩
      · obtain ⟨p, hp, rfl⟩ := mem q hq; exact ⟨(ih1 p hp).1, (ih2 p hp).1⟩
      have hdom : M.enum (g'.map fun q => M.ofVal ι q.1) = M.enum (g.map fun p => M.ofVal ι p.1) := by
        rw [enum_eq_iff h]
        intro z; simp only [List.mem_map]
        constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨p, hp, rfl⟩ := mem q hq
          exact ⟨p, hp, (ih1 p hp).2.symm⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨_, comp p hp, (ih1 p hp).2⟩
      rw [ofVal_fcn, ofVal_fcn, hdom]
      apply Fcn_congr h
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hx)
      have l1 := lookup_ofVal nd' (comp p hp)
      rw [(ih1 p hp).2, (ih2 p hp).2] at l1
      rw [l1, lookup_ofVal nd hp]

/-- The evaluator's order is the same element of every model. -/
theorem canon_sound {v : Val} (g : Ground v) (w : M.Wf ι v) :
    M.Wf ι v.canon ∧ M.ofVal ι v.canon = M.ofVal ι v :=
  canon_sound_n h _ v (Nat.lt_succ_self _) g w

omit h in
@[simp] theorem ofVal_bool (b : Bool) : M.ofVal ι (.bool b) = if b then M.TRUE else M.FALSE := by rw [ofVal]
omit h in
@[simp] theorem ofVal_int (n : _root_.Int) : M.ofVal ι (.int n) = M.ofInt n := by rw [ofVal]
omit h in
@[simp] theorem ofVal_str (s : _root_.String) : M.ofVal ι (.str s) = M.str s := by rw [ofVal]

/-! ## The evaluator -/

/-- A value of ref's that stands for `u`: nothing kept unevaluated, its
functions mapping no element twice. -/
def Rep (M : Model U) (ι : _root_.String → U) (v : Val) (u : U) : Prop :=
  Ground v ∧ M.Wf ι v ∧ u = M.ofVal ι v

omit h in
theorem rep_bool (b : Bool) : Rep M ι (.bool b) (if b then M.TRUE else M.FALSE) :=
  ⟨.bool b, by rw [Wf] <;> simp, by simp⟩
omit h in
theorem rep_int (n : _root_.Int) : Rep M ι (.int n) (M.ofInt n) := ⟨.int n, by rw [Wf] <;> simp, by simp⟩

/-- An element that is TRUE or FALSE, as each connective's is. -/
def IsBool (M : Model U) (X : U) : Prop := X = M.TRUE ∨ X = M.FALSE

omit h in
theorem rep_of_holds {X : U} {b : Bool} (hX : M.IsBool X) (e : M.holds X ↔ b = true) :
    Rep M ι (.bool b) X := by
  refine ⟨.bool b, by rw [Wf] <;> simp, ?_⟩
  rw [ofVal_bool]
  cases b
  · rcases hX with rfl | rfl
    · exact absurd (e.1 rfl) (by simp)
    · rfl
  · exact (e.2 rfl : X = M.TRUE)

omit h in
@[simp] theorem holds_ofVal_bool {b : Bool} : M.holds (M.ofVal ι (.bool b)) ↔ b = true := by
  rw [ofVal_bool]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
  · simp [holds]

omit h in
theorem holds_of_rep {X : U} {b : Bool} (r : Rep M ι (.bool b) X) : M.holds X ↔ b = true := by
  rw [r.2.2, ofVal_bool]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
  · simp [holds]

omit h in
theorem isBool_cond {A : U} : M.IsBool (M.cond A M.TRUE M.FALSE) := by
  by_cases ha : M.holds A
  · exact .inl (cond_pos ha _ _)
  · exact .inr (cond_neg ha _ _)

omit h in
theorem isBool_cond2 {A X Y : U} (hX : M.IsBool X) (hY : M.IsBool Y) : M.IsBool (M.cond A X Y) := by
  by_cases ha : M.holds A
  · rw [cond_pos ha]; exact hX
  · rw [cond_neg ha]; exact hY

omit h in
theorem isBool_true : M.IsBool M.TRUE := .inl rfl
omit h in
theorem isBool_false : M.IsBool M.FALSE := .inr rfl
omit h in
theorem isBool_not {A : U} : M.IsBool (M.not A) := isBool_cond2 isBool_false isBool_true
omit h in
theorem isBool_conj {A B : U} : M.IsBool (M.conj A B) := isBool_cond2 isBool_cond isBool_false
omit h in
theorem isBool_disj {A B : U} : M.IsBool (M.disj A B) := isBool_cond2 isBool_true isBool_cond
omit h in
theorem isBool_imp {A B : U} : M.IsBool (M.imp A B) := isBool_cond2 isBool_cond isBool_true
omit h in
theorem isBool_iff {A B : U} : M.IsBool (M.iff A B) := isBool_conj
omit h in
theorem isBool_eq {a b : U} : M.IsBool (M.eq a b) := by
  by_cases e : M.holds (M.eq a b)
  · exact .inl e
  · exact .inr (M.eqBoolean a b e)
omit h in
theorem isBool_Ex {P : U → U} : M.IsBool (M.Ex P) := isBool_eq
omit h in
theorem isBool_All {P : U → U} : M.IsBool (M.All P) := isBool_not
theorem isBool_mem {x A : U} : M.IsBool (M.mem x A) := mem_bool h x A

/-- The operators the theorem covers. -/
def coreOps : List _root_.String :=
  ["IF", "~", "/\\", "\\/", "=>", "<=>", "=", "#", "\\in", "\\notin", "{}",
   "+", "-", "*", "<", "<=", ">", ">=", "-.", "<<>>", "..", "DOMAIN", "app"]

/-- Names bound to values, each standing for its element. -/
inductive EnvRep (M : Model U) (ι : _root_.String → U) : Env → Scope U → Prop
  | nil : EnvRep M ι [] []
  | val {x v u ρ ρ'} : x ∉ coreOps → Rep M ι v u → EnvRep M ι ρ ρ' →
      EnvRep M ι ((x, .val v) :: ρ) ((x, .exp fun _ => u) :: ρ')

omit h in
theorem EnvRep.lookup {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι ρ ρ') (x : _root_.String) :
    (ρ.lookup x = none ∧ ρ'.lookup x = none) ∨
    ∃ v u, ρ.lookup x = some (.val v) ∧ ρ'.lookup x = some (.exp fun _ => u) ∧ Rep M ι v u := by
  induction hr with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @val y v u ρ ρ' _ r _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact .inr ⟨v, u, by simp, by simp, r⟩
    · have : (x == y) = false := by simp [e]
      simp only [this]; exact ih

omit h in
theorem EnvRep.lookup_op {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι ρ ρ') {o : _root_.String}
    (ho : o ∈ coreOps) : ρ.lookup o = none ∧ ρ'.lookup o = none := by
  induction hr with
  | nil => exact ⟨rfl, rfl⟩
  | @val y v u ρ ρ' hy _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih

omit h in
/-- A list of values standing for a list's elements. -/
theorem mapM_rep {α} {l : List α} {f : α → Ref.M Val} {g : α → U}
    (hf : ∀ a ∈ l, ∀ v, f a = .ok v → Rep M ι v (g a)) :
    ∀ {vs}, l.mapM f = .ok vs → (∀ v ∈ vs, Ground v ∧ M.Wf ι v) ∧ l.map g = vs.map (M.ofVal ι) := by
  induction l with
  | nil => intro vs e; cases e; simp
  | cons a l ih =>
    intro vs e
    rw [List.mapM_cons] at e
    rcases ea : f a with _ | v
    · rw [ea] at e; cases e
    rcases el : l.mapM f with _ | vs'
    · rw [ea, el] at e; cases e
    rw [ea, el] at e; cases e
    have ⟨g1, g2⟩ := ih (fun a ha => hf a (.tail _ ha)) el
    have r := hf a (.head _) v ea
    refine ⟨fun u hu => ?_, by simp [r.2.2, g2]⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨r.1, r.2.1⟩
    · exact g1 u hu

omit h in
theorem prim_op {o : _root_.String} (ho : o ∉ ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED"])
    (es : List (Exp U)) : M.prim o es = fun m => M.op o (es.map (· m)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
  unfold prim; split <;> simp_all

omit h in
theorem denList_eq (ρ : Scope U) : ∀ l : List Expr, M.denList ρ l = l.map (M.den ρ)
  | [] => by rw [denList]; rfl
  | e :: l => by rw [denList, denList_eq ρ l]; rfl

/-! ## Sequences and intervals -/

omit h in
theorem map_zip_pair {α β γ δ} (f : α → γ) (g : β → δ) (l₁ : List α) (l₂ : List β) :
    (l₁.zip l₂).map (fun p => (f p.1, g p.2)) = (l₁.map f).zip (l₂.map g) := by
  rw [List.zip_map]; rfl

omit h in
theorem map_fst_zip' {α β γ} (f : α → γ) {l₁ : List α} {l₂ : List β} (hl : l₁.length ≤ l₂.length) :
    (l₁.zip l₂).map (fun p => f p.1) = l₁.map f := by
  rw [show (fun p : α × β => f p.1) = f ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip hl]

omit h in
theorem mem_zip_range {α β} {f : _root_.Nat → α} {l : List β} {p : α × β} :
    p ∈ ((List.range l.length).map f).zip l ↔ ∃ i, ∃ hi : i < l.length, p = (f i, l[i]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_map, List.length_range, Nat.min_self] at hi
    exact ⟨i, hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp [hi], by simp⟩

/-- `a..b`, the numbers ref lists. -/
theorem enum_range (a b : _root_.Int) :
    M.enum ((List.range (b - a + 1).toNat).map fun i : _root_.Nat => M.ofInt (a + i)) =
      M.intvl (M.ofInt a) (M.ofInt b) := by
  apply ext h; intro z
  rw [holds_mem_enum h, holds_mem_intvl h, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; exact ⟨_, rfl, by omega, by omega⟩
  · rintro ⟨r, rfl, h1, h2⟩; exact ⟨(r - a).toNat, List.mem_range.2 (by omega), by congr 1; omega⟩

theorem enum_seqDom (n : _root_.Nat) :
    M.enum ((List.range n).map fun i : _root_.Nat => M.ofInt ((i : _root_.Int) + 1)) =
      M.intvl M.one (M.ofInt n) := by
  have := enum_range h 1 n
  rw [← one_eq h, show ((n : _root_.Int) - 1 + 1).toNat = n by omega] at this
  rw [← this]; congr 1; apply List.map_congr_left; intro i _; congr 1; omega

theorem rep_tuple {vs : List Val} (hvs : ∀ v ∈ vs, Ground v ∧ M.Wf ι v) :
    Rep M ι (Ref.tuple vs) (M.tuple (vs.map (M.ofVal ι))) := by
  unfold Ref.tuple
  have keys : ∀ p ∈ ((List.range vs.length).map fun i => Val.int (i + 1 : _root_.Nat)).zip vs,
      ∃ i, ∃ hi : i < vs.length, p = (Val.int (i + 1 : _root_.Nat), vs[i]) := fun p hp => mem_zip_range.1 hp
  refine ⟨.fcn (fun p hp => ?_) (fun p hp => ?_) (fun p hp q hq e => ?_), wf_fcn.2 ⟨fun p hp => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := keys p hp; exact .int _
  · obtain ⟨i, hi, rfl⟩ := keys p hp; exact (hvs _ (List.getElem_mem hi)).1
  · obtain ⟨i, hi, rfl⟩ := keys p hp
    obtain ⟨j, hj, rfl⟩ := keys q hq
    simp only [Feq, Val.feq, beq_iff_eq] at e
    have : i = j := by omega
    subst this; exact feq_refl (hvs _ (List.getElem_mem hi)).1
  · obtain ⟨i, hi, rfl⟩ := keys p hp; exact ⟨by rw [Wf] <;> simp, (hvs _ (List.getElem_mem hi)).2⟩
  · rw [map_fst_zip' _ (by simp), List.map_map]
    refine List.Pairwise.map _ (fun i j hne e => hne ?_) List.nodup_range
    have := ofInt_inj h (by simpa using e); omega
  · rw [tuple_eq h, seqOf, ofVal_fcn, List.length_map]
    have e1 : (((List.range vs.length).map fun i => Val.int (i + 1 : _root_.Nat)).zip vs).map
        (fun p => (M.ofVal ι p.1, M.ofVal ι p.2)) = seqGraph M (vs.map (M.ofVal ι)) := by
      unfold seqGraph
      rw [map_zip_pair, List.map_map, List.length_map]
      congr 1; apply List.map_congr_left; intro i _; simp
    rw [e1, map_fst_zip' _ (by simp), List.map_map, ← enum_seqDom h]
    congr 2; apply List.map_congr_left; intro i _; simp

/-! The strict operators the theorem covers, unfolded. -/
section
variable (c : Ctx) (a b : Val)
omit h
theorem strict1_not : c.strict1 "~" a = .bool <$> (! ·) <$> asBool a := by unfold Ctx.strict1; rfl
theorem strict1_neg : c.strict1 "-." a = (do pure (.int (- (← asInt a))) : Ref.M Val) := by unfold Ctx.strict1; rfl
theorem strict2_iff : c.strict2 "<=>" a b =
    (do (fun x y => (pure (.bool (x == y)) : Ref.M Val)) (← asBool a) (← asBool b)) := by unfold Ctx.strict2; rfl
theorem strict2_conn {o} (ho : o = "/\\" ∨ o = "\\/" ∨ o = "=>") :
    c.strict2 o a b = .bool <$> connective o (asBool a) (asBool b) := by
  rcases ho with rfl | rfl | rfl <;> (unfold Ctx.strict2; rfl)
theorem strict2_eq : c.strict2 "=" a b = .bool <$> c.eq a b := by unfold Ctx.strict2; rfl
theorem strict2_neq : c.strict2 "#" a b = .bool <$> (! ·) <$> c.eq a b := by unfold Ctx.strict2; rfl
theorem strict2_in : c.strict2 "\\in" a b = .bool <$> c.mem a b := by unfold Ctx.strict2; rfl
theorem strict2_notin : c.strict2 "\\notin" a b = .bool <$> (! ·) <$> c.mem a b := by unfold Ctx.strict2; rfl
theorem strict2_plus : c.strict2 "+" a b =
    (do (fun x y => (pure (.int (x + y)) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_minus : c.strict2 "-" a b =
    (do (fun x y => (pure (.int (x - y)) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_times : c.strict2 "*" a b =
    (do (fun x y => (pure (.int (x * y)) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_lt : c.strict2 "<" a b =
    (do (fun x y => (pure (.bool (decide (x < y))) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_gt : c.strict2 ">" a b =
    (do (fun x y => (pure (.bool (decide (x > y))) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_le : c.strict2 "<=" a b =
    (do (fun x y => (pure (.bool (decide (x ≤ y))) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict1_domain : c.strict1 "DOMAIN" a = Ctx.domain a := by unfold Ctx.strict1; rfl
theorem strict2_app : c.strict2 "app" a b = c.app a b := by unfold Ctx.strict2; rfl
/-- `x..y`, as ref lists it. -/
def rangeOf (x y : _root_.Int) : Ref.M Val :=
  if y - x ≥ limit then unknown "a range too large to enumerate"
  else pure (Val.set ((List.range (y - x + 1).toNat).map fun (i : _root_.Nat) => Val.int (x + i)))
theorem strict2_range : c.strict2 ".." a b = (do rangeOf (← asInt a) (← asInt b)) := by
  unfold Ctx.strict2; rfl
theorem strict2_ge : c.strict2 ">=" a b =
    (do (fun x y => (pure (.bool (decide (x ≥ y))) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
end

/-- A step of `Ctx.distinct`: `v` kept unless `=` to one kept. -/
def distinctStep (c : Ctx) (out : List Val) (v : Val) : Ref.M (List Val) := do
  pure (if ← settle (anyOf (out.map (c.eq v))) then out else out ++ [v])

omit h in
@[simp] theorem tie_O (O : Oracle) (w : World) : ∀ n, (tie O w n).O = O
  | 0 | _ + 1 => rfl
omit h in
@[simp] theorem tie_w (O : Oracle) (w : World) : ∀ n, (tie O w n).w = w
  | 0 | _ + 1 => rfl

section
variable {w : World} {n : _root_.Nat} (hι : ∀ x y, ι x = ι y → x = y)
include hι

theorem eq_rep {a b : Val} {A B : U} {r : Bool} (ra : Rep M ι a A) (rb : Rep M ι b B)
    (e : (tie Oracle.exec w n).eq a b = .ok r) : Rep M ι (.bool r) (M.eq A B) := by
  refine rep_of_holds isBool_eq ?_
  rw [holds_eq, ra.2.2, rb.2.2]
  exact (eq_sound h hι w n ra.1 rb.1 ra.2.1 rb.2.1 e).symm

theorem mem_rep {a b : Val} {A B : U} {r : Bool} (ra : Rep M ι a A) (rb : Rep M ι b B)
    (e : (tie Oracle.exec w n).mem a b = .ok r) : Rep M ι (.bool r) (M.mem A B) := by
  obtain ⟨gb, wb, rfl⟩ := rb
  cases gb with
  | set gl =>
    refine rep_of_holds (isBool_mem h) ?_
    rw [ra.2.2]
    exact (mem_sound h hι w n ra.1 gl ra.2.1 (wf_set.1 wb) e).symm
  | _ => cases n <;> simp [tie, tie_O, Ctx.member, Oracle.exec, undef, unknown, throw, throwThe,
      MonadExceptOf.throw] at e

omit h hι in
/-- A step of `distinct`. -/
theorem distinct_eq (c : Ctx) (vs : List Val) : c.distinct vs = vs.foldlM (fun out v => distinctStep c out v) [] := rfl

theorem distinct_rep {c : Ctx} (hc : c = tie Oracle.exec w n) : ∀ (vs acc out : List Val),
    (∀ v ∈ acc ++ vs, Ground v ∧ M.Wf ι v) → vs.foldlM (fun out v => distinctStep c out v) acc = .ok out →
    (∀ u ∈ out, u ∈ acc ∨ u ∈ vs) ∧ (∀ v ∈ acc ++ vs, ∃ u ∈ out, M.ofVal ι v = M.ofVal ι u)
  | [], acc, out, _, e => by
    cases e; exact ⟨fun u hu => .inl hu, fun v hv => ⟨v, by simpa using hv, rfl⟩⟩
  | v :: vs, acc, out, hg, e => by
    rw [List.foldlM_cons] at e
    rcases es' : distinctStep c acc v with _ | acc'
    · rw [es'] at e; cases e
    rw [es'] at e; simp only [bind, Except.bind] at e
    unfold distinctStep at es'
    rcases es : settle (anyOf (acc.map (c.eq v))) with _ | b
    · simp [es, bind, Except.bind] at es'
    simp only [es, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at es'
    subst es'
    have gv := hg v (by simp)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at e
      have ih := distinct_rep hc vs (acc ++ [v]) out (fun u hu => hg u (by simpa [or_assoc] using hu)) e
      refine ⟨fun u hu => ?_, fun u hu => ih.2 u (by simpa [or_assoc] using hu)⟩
      rcases ih.1 u hu with h1 | h1
      · simp at h1; rcases h1 with h1 | rfl
        · exact .inl h1
        · exact .inr (.head _)
      · exact .inr (.tail _ h1)
    · simp only [↓reduceIte] at e
      have ih := distinct_rep hc vs acc out (fun u hu => hg u (by simp at hu ⊢; rcases hu with hu | hu <;> simp [hu])) e
      refine ⟨fun u hu => (ih.1 u hu).imp id (.tail _), fun u hu => ?_⟩
      -- `v` is `=` to one before it
      obtain ⟨m, hm, em⟩ := anyOf_true (settle_ok es)
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hm
      have gu' := hg u' (by simp [hu'])
      have e' := (eq_sound h hι w n gv.1 gu'.1 gv.2 gu'.2 (hc ▸ em)).1 rfl
      simp only [List.mem_append, List.mem_cons] at hu
      rcases hu with hu | rfl | hu
      · exact ih.2 u (by simp [hu])
      · obtain ⟨x, hx, ex⟩ := ih.2 u' (by simp [hu']); exact ⟨x, hx, e'.trans ex⟩
      · exact ih.2 u (by simp [hu])

theorem mkSet_rep {vs : List Val} {r : Val} (hvs : ∀ v ∈ vs, Ground v ∧ M.Wf ι v)
    (e : (tie Oracle.exec w n).mkSet vs = .ok r) : Rep M ι r (M.enum (vs.map (M.ofVal ι))) := by
  unfold Ctx.mkSet at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  rcases ed : (tie Oracle.exec w n).distinct vs with _ | out
  · rw [ed] at e; cases e
  rw [ed] at e; cases e
  rw [distinct_eq] at ed
  have ⟨h1, h2⟩ := distinct_rep h hι rfl vs [] out (by simpa using hvs) ed
  have h1 : ∀ u ∈ out, u ∈ vs := fun u hu => (h1 u hu).resolve_left (by simp)
  refine ⟨.set fun u hu => (hvs u (h1 u hu)).1, wf_set.2 fun u hu => (hvs u (h1 u hu)).2, ?_⟩
  rw [ofVal_set, enum_eq_iff h]
  intro z; simp only [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, e⟩ := h2 v (by simpa using hv); exact ⟨u, hu, e.symm⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, h1 u hu, rfl⟩

omit h hι in
theorem asBool_ok {v : Val} {b : Bool} (e : asBool v = .ok b) : v = .bool b := by
  cases v <;> simp [asBool, undef, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at e ⊢; exact e

omit h hι in
theorem asInt_ok {v : Val} {z : _root_.Int} (e : asInt v = .ok z) : v = .int z := by
  cases v <;> simp [asInt, undef, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at e ⊢; exact e

omit h hι in
/-- Integers `x`, `y` of `a` and `b`, where both are. -/
theorem ints_ok {β} {a b : Val} {f : _root_.Int → _root_.Int → Ref.M β} {r : β}
    (e : (do f (← asInt a) (← asInt b)) = .ok r) : ∃ x y, a = .int x ∧ b = .int y ∧ f x y = .ok r := by
  rcases ha : asInt a with _ | x
  · rw [ha] at e; cases e
  rcases hb : asInt b with _ | y
  · rw [ha, hb] at e; cases e
  rw [ha, hb] at e
  exact ⟨x, y, asInt_ok ha, asInt_ok hb, e⟩

omit h hι in
theorem bools_ok {β} {a b : Val} {f : Bool → Bool → Ref.M β} {r : β}
    (e : (do f (← asBool a) (← asBool b)) = .ok r) : ∃ x y, a = .bool x ∧ b = .bool y ∧ f x y = .ok r := by
  rcases ha : asBool a with _ | x
  · rw [ha] at e; cases e
  rcases hb : asBool b with _ | y
  · rw [ha, hb] at e; cases e
  rw [ha, hb] at e
  exact ⟨x, y, asBool_ok ha, asBool_ok hb, e⟩

omit h hι in
theorem eq_of_holds_iff {X : U} {p : Prop} [Decidable p] (hX : M.IsBool X) (e : M.holds X ↔ p) :
    X = if p then M.TRUE else M.FALSE := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; exact e.2 hp
  · simp only [hp, ↓reduceIte]; rcases hX with rfl | rfl
    · exact absurd (e.1 rfl) hp
    · rfl

omit hι in
theorem less_ofInt (a b : _root_.Int) : M.less (M.ofInt a) (M.ofInt b) = if a < b then M.TRUE else M.FALSE := by
  refine eq_of_holds_iff isBool_conj ?_
  rw [less, holds_conj, holds_leq_ofInt h, holds_not, holds_eq]
  constructor
  · rintro ⟨h1, h2⟩; have : a ≠ b := fun e => h2 (by rw [e]); omega
  · intro h3; exact ⟨by omega, fun e => by have := ofInt_inj h e; omega⟩

omit h hι in
theorem rep_ofBool {X : U} {b : Bool} (hX : X = if b then M.TRUE else M.FALSE) : Rep M ι (.bool b) X := by
  subst hX; exact rep_bool b

end

/-! ## The connectives, where a side decides them -/
section
variable {X Y : U}
omit h in
theorem conj_false_left : M.conj M.FALSE Y = M.FALSE := cond_neg not_holds_false _ _
omit h in
theorem conj_false_right : M.conj X M.FALSE = M.FALSE := by
  unfold conj; rw [cond_neg not_holds_false]
  by_cases hx : M.holds X
  · rw [cond_pos hx]
  · rw [cond_neg hx]
omit h in
theorem conj_true_true : M.conj M.TRUE M.TRUE = M.TRUE := by unfold conj; rw [cond_pos rfl, cond_pos rfl]
omit h in
theorem disj_true_left : M.disj M.TRUE Y = M.TRUE := cond_pos rfl _ _
omit h in
theorem disj_true_right : M.disj X M.TRUE = M.TRUE := by
  unfold disj; rw [cond_pos (show M.holds M.TRUE from rfl)]
  by_cases hx : M.holds X
  · rw [cond_pos hx]
  · rw [cond_neg hx]
omit h in
theorem disj_false_false : M.disj M.FALSE M.FALSE = M.FALSE := by
  unfold disj; rw [cond_neg not_holds_false, cond_neg not_holds_false]
omit h in
theorem imp_false_left : M.imp M.FALSE Y = M.TRUE := cond_neg not_holds_false _ _
omit h in
theorem imp_true_right : M.imp X M.TRUE = M.TRUE := by
  unfold imp; rw [cond_pos (show M.holds M.TRUE from rfl)]
  by_cases hx : M.holds X
  · rw [cond_pos hx]
  · rw [cond_neg hx]
omit h in
theorem imp_true_false : M.imp M.TRUE M.FALSE = M.FALSE := by
  unfold imp; rw [cond_pos rfl, cond_neg not_holds_false]
end

omit h in
theorem map_not_ok {x : Ref.M Bool} {b : Bool} (e : ((! ·) <$> x) = .ok b) : x = .ok (!b) := by
  rcases x with _ | y
  · cases e
  · cases e; simp

omit h in
theorem anyOf_two_true {x y : Ref.M Bool} (e : anyOf [x, y] = .ok true) : x = .ok true ∨ y = .ok true := by
  obtain ⟨m, hm, em⟩ := anyOf_true e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact .inl em
  · exact .inr em

omit h in
theorem anyOf_two_false {x y : Ref.M Bool} (e : anyOf [x, y] = .ok false) : x = .ok false ∧ y = .ok false :=
  ⟨anyOf_false e x (by simp), anyOf_false e y (by simp)⟩

omit h in
/-- `/\`, `\/` and `=>`, where a side that decides one decides it, as in every model. -/
theorem connective_rep {o : _root_.String} (ho : o = "/\\" ∨ o = "\\/" ∨ o = "=>") {x y : Ref.M Bool}
    (hx : ∀ b, x = .ok b → X = if b then M.TRUE else M.FALSE)
    (hy : ∀ b, y = .ok b → Y = if b then M.TRUE else M.FALSE) {r : Bool}
    (e : connective o x y = .ok r) : M.op o [X, Y] = if r then M.TRUE else M.FALSE := by
  unfold connective at e
  replace e := boolean_ok e
  rcases ho with rfl | rfl | rfl
  · show M.conj X Y = _
    simp only [beq_self_eq_true, ↓reduceIte] at e
    cases r
    · obtain ⟨m, hm, em⟩ := allOf_false e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [hx _ em]; simpa using conj_false_left
      · rw [hy _ em]; simpa using conj_false_right
    · have := allOf_true e
      rw [hx _ (this x (by simp)), hy _ (this y (by simp))]; simpa using conj_true_true
  · show M.disj X Y = _
    simp only [show ("\\/" == "/\\") = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at e
    cases r
    · have ⟨e1, e2⟩ := anyOf_two_false e
      rw [hx _ e1, hy _ e2]; simpa using disj_false_false
    · rcases anyOf_two_true e with e1 | e1
      · rw [hx _ e1]; simpa using disj_true_left
      · rw [hy _ e1]; simpa using disj_true_right
  · show M.imp X Y = _
    simp only [show ("=>" == "/\\") = false from rfl, show ("=>" == "\\/") = false from rfl,
      ↓reduceIte, Bool.false_eq_true] at e
    cases r
    · have ⟨e1, e2⟩ := anyOf_two_false e
      rw [hx _ (map_not_ok e1), hy _ e2]; simpa using imp_true_false
    · rcases anyOf_two_true e with e1 | e1
      · rw [hx _ (map_not_ok e1)]; simpa using imp_false_left
      · rw [hy _ e1]; simpa using imp_true_right

omit h in
theorem bool_map_ok {x : Ref.M Bool} {r : Val} (e : Val.bool <$> x = .ok r) : ∃ b, x = .ok b ∧ r = .bool b := by
  rcases x with _ | b
  · cases e
  · cases e; exact ⟨b, rfl, rfl⟩

omit h in
theorem bool_map_not_ok {x : Ref.M Bool} {r : Val} (e : Val.bool <$> (! ·) <$> x = .ok r) :
    ∃ b, x = .ok b ∧ r = .bool (!b) := by
  rcases x with _ | b
  · cases e
  · cases e; exact ⟨b, rfl, rfl⟩

omit h in
theorem neg_ok {a r : Val} (e : (do pure (.int (- (← asInt a))) : Ref.M Val) = .ok r) :
    ∃ z, a = .int z ∧ r = .int (-z) := by
  rcases ha : asInt a with _ | z
  · rw [ha] at e; cases e
  · rw [ha] at e; cases e; exact ⟨z, asInt_ok ha, rfl⟩

omit h in
theorem asBool_rep {a : Val} : ∀ b, asBool a = .ok b → M.ofVal ι a = if b then M.TRUE else M.FALSE :=
  fun b e => by rw [asBool_ok e, ofVal_bool]

section
variable {w : World} {n : _root_.Nat} (hι : ∀ x y, ι x = ι y → x = y)
include h hι

variable {c : Ctx} (hc : c = tie Oracle.exec w n)
include hc

omit h hι hc in
theorem not_rep {a r : Val} (e : c.strict1 "~" a = .ok r) : Rep M ι r (M.op "~" [M.ofVal ι a]) := by
  rw [strict1_not] at e
  obtain ⟨x, ex, rfl⟩ := bool_map_not_ok e
  cases asBool_ok ex
  show Rep M ι _ (M.not _)
  exact rep_of_holds isBool_not (by rw [holds_not, holds_ofVal_bool]; cases x <;> simp)

omit hι hc in
theorem neg_rep {a r : Val} (e : c.strict1 "-." a = .ok r) : Rep M ι r (M.op "-." [M.ofVal ι a]) := by
  rw [strict1_neg] at e
  obtain ⟨x, rfl, rfl⟩ := neg_ok e
  show Rep M ι _ (M.uminus _); rw [ofVal_int, uminus_ofInt h]; exact rep_int _

omit h hι hc in
theorem conn_rep {o : _root_.String} (ho : o = "/\\" ∨ o = "\\/" ∨ o = "=>") {a b r : Val}
    (e : c.strict2 o a b = .ok r) : Rep M ι r (M.op o [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_conn _ _ _ ho] at e
  obtain ⟨x, ec, rfl⟩ := bool_map_ok e
  exact rep_ofBool (connective_rep ho asBool_rep asBool_rep ec)

omit h hι hc in
theorem iff_rep {a b r : Val} (e : c.strict2 "<=>" a b = .ok r) :
    Rep M ι r (M.op "<=>" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_iff] at e
  obtain ⟨x, y, rfl, rfl, e⟩ := bools_ok e; cases e
  show Rep M ι _ (M.iff _ _)
  exact rep_of_holds isBool_iff (by
    rw [holds_iff, holds_ofVal_bool, holds_ofVal_bool]
    cases x <;> cases y <;> simp)

theorem eq2_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "=" a b = .ok r) : Rep M ι r (M.op "=" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_eq] at e
  obtain ⟨x, ee, rfl⟩ := bool_map_ok e
  exact eq_rep h hι ra rb (hc ▸ ee)

theorem neq_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "#" a b = .ok r) : Rep M ι r (M.op "#" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_neq] at e
  obtain ⟨x, ee, rfl⟩ := bool_map_not_ok e
  have := eq_rep h hι ra rb (hc ▸ ee)
  show Rep M ι _ (M.not _)
  exact rep_of_holds isBool_not (by rw [holds_not, holds_of_rep this]; cases x <;> simp)

theorem in_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\in" a b = .ok r) : Rep M ι r (M.op "\\in" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_in] at e
  obtain ⟨x, ee, rfl⟩ := bool_map_ok e
  exact mem_rep h hι ra rb (hc ▸ ee)

theorem notin_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\notin" a b = .ok r) : Rep M ι r (M.op "\\notin" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_notin] at e
  obtain ⟨x, ee, rfl⟩ := bool_map_not_ok e
  have := mem_rep h hι ra rb (hc ▸ ee)
  show Rep M ι _ (M.not (M.mem _ _))
  exact rep_of_holds isBool_not (by rw [holds_not, holds_of_rep this]; cases x <;> simp)

omit hι hc in
theorem arith_rep {o : _root_.String} (ho : o ∈ ["+", "-", "*", "<", ">", "<=", ">="]) {a b r : Val}
    (e : c.strict2 o a b = .ok r) : Rep M ι r (M.op o [M.ofVal ι a, M.ofVal ι b]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [strict2_plus] at e; obtain ⟨x, y, rfl, rfl, e⟩ := ints_ok e; cases e
    show Rep M ι _ (M.addint _ _); rw [ofVal_int, ofVal_int, addint_ofInt h]; exact rep_int _
  · rw [strict2_minus] at e; obtain ⟨x, y, rfl, rfl, e⟩ := ints_ok e; cases e
    show Rep M ι _ (M.subint _ _); rw [ofVal_int, ofVal_int, subint_ofInt h]; exact rep_int _
  · rw [strict2_times] at e; obtain ⟨x, y, rfl, rfl, e⟩ := ints_ok e; cases e
    show Rep M ι _ (M.multint _ _); rw [ofVal_int, ofVal_int, multint_ofInt h]; exact rep_int _
  · rw [strict2_lt] at e; obtain ⟨x, y, rfl, rfl, e⟩ := ints_ok e; cases e
    show Rep M ι _ (M.less _ _); rw [ofVal_int, ofVal_int]; exact rep_ofBool (by rw [less_ofInt h]; simp)
  · rw [strict2_gt] at e; obtain ⟨x, y, rfl, rfl, e⟩ := ints_ok e; cases e
    show Rep M ι _ (M.less _ _); rw [ofVal_int, ofVal_int]; exact rep_ofBool (by rw [less_ofInt h]; simp)
  · rw [strict2_le] at e; obtain ⟨x, y, rfl, rfl, e⟩ := ints_ok e; cases e
    show Rep M ι _ (M.leq _ _); rw [ofVal_int, ofVal_int]; exact rep_ofBool (by rw [leq_ofInt h]; simp)
  · rw [strict2_ge] at e; obtain ⟨x, y, rfl, rfl, e⟩ := ints_ok e; cases e
    show Rep M ι _ (M.leq _ _); rw [ofVal_int, ofVal_int]; exact rep_ofBool (by rw [leq_ofInt h]; simp)

omit hι hc in
theorem range_rep {a b r : Val} (e : c.strict2 ".." a b = .ok r) :
    Rep M ι r (M.op ".." [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_range] at e
  obtain ⟨x, y, rfl, rfl, e'⟩ := ints_ok e
  unfold rangeOf at e'
  split at e'
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e'
  cases e'
  show Rep M ι _ (M.intvl _ _)
  refine ⟨.set fun u hu => ?_, wf_set.2 fun u hu => ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu; exact .int _
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu; rw [Wf] <;> simp
  · rw [ofVal_int, ofVal_int, ← enum_range h, ofVal_set, List.map_map]
    congr 1; apply List.map_congr_left; intro i _; simp

omit hι hc in
theorem domain_rep {a r : Val} (ra : Rep M ι a (M.ofVal ι a)) (e : c.strict1 "DOMAIN" a = .ok r) :
    Rep M ι r (M.op "DOMAIN" [M.ofVal ι a]) := by
  rw [strict1_domain] at e
  show Rep M ι r (M.DOMAIN _)
  obtain ⟨ga, wa, -⟩ := ra
  cases ga with
  | fcn hk hv hf =>
    rename_i g
    cases e
    refine ⟨.set fun u hu => ?_, wf_keys wa, (ofVal_keys h g).symm⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact hk p hp
  | str t =>
    cases e
    refine ⟨.set fun u hu => ?_, wf_set.2 fun u hu => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu; exact .int _
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu; rw [Wf] <;> simp
    · rw [ofVal_str, str, tuple_eq h, seqOf, DOMAIN_Fcn h, List.length_map, String.length_toList,
        ← enum_seqDom h, ofVal_set, List.map_map]
      congr 1; apply List.map_congr_left; intro i _; simp
  | _ => simp [Ctx.domain, undef, throw, throwThe, MonadExceptOf.throw] at e

omit hc in
theorem lookupIn_rep {c' : Ctx} (hc' : c' = tie Oracle.exec w n) {a r : Val} (ga : Ground a) (wa : M.Wf ι a) :
    ∀ g : List (Val × Val), (∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1) → c'.lookupIn a g = .ok r →
      ∃ p ∈ g, M.ofVal ι a = M.ofVal ι p.1 ∧ r = p.2
  | [], _, e => by simp [Ctx.lookupIn, undef, throw, throwThe, MonadExceptOf.throw] at e
  | (k, v) :: g, hg, e => by
    unfold Ctx.lookupIn at e
    rcases ek : c'.eq a k with _ | b
    · rw [ek] at e; cases e
    rw [ek] at e
    cases b
    · obtain ⟨p, hp, e'⟩ := lookupIn_rep hc' ga wa g (fun p hp => hg p (.tail _ hp)) e
      exact ⟨p, .tail _ hp, e'⟩
    · have gk := hg (k, v) (.head _)
      simp only [bind, Except.bind, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at e
      exact ⟨(k, v), .head _, (eq_sound h hι w n ga gk.1 wa gk.2 (hc' ▸ ek)).1 rfl, e.symm⟩

omit hc in
theorem app_rep {f a r : Val} (rf : Rep M ι f (M.ofVal ι f)) (ra : Rep M ι a (M.ofVal ι a))
    (e : (tie Oracle.exec w n).app f a = .ok r) : Rep M ι r (M.fapply (M.ofVal ι f) (M.ofVal ι a)) := by
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ k =>
    change (tie Oracle.exec w k).apply f a = .ok r at e
    obtain ⟨gf, wf, -⟩ := rf
    unfold Ctx.apply at e
    cases gf with
    | fcn hk hv hf =>
      rename_i g
      have nd := (wf_fcn.1 wf).2
      obtain ⟨p, hp, ea, rfl⟩ := lookupIn_rep h hι (n := k) rfl ra.1 ra.2.1 g
        (fun p hp => ⟨hk p hp, ((wf_fcn.1 wf).1 p hp).1⟩) e
      refine ⟨hv p hp, ((wf_fcn.1 wf).1 p hp).2, ?_⟩
      rw [ofVal_fcn, ea, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp)),
        lookup_ofVal nd hp]
    | str t =>
      simp only [Ctx.domain, bind, Except.bind, pure, Except.pure] at e
      split at e
      · cases e
      · split at e <;> simp [unknown, undef, throw, throwThe, MonadExceptOf.throw] at e
    | _ => simp [undef, throw, throwThe, MonadExceptOf.throw] at e

/-- The strict operators the theorem covers, of values that stand for their operands. -/
theorem strict_rep {o : _root_.String} {vs : List Val} {r : Val} (ho : o ∈ coreOps)
    (hvs : ∀ v ∈ vs, Ground v ∧ M.Wf ι v)
    (e : c.strict o vs = .ok r) : Rep M ι r (M.op o (vs.map (M.ofVal ι))) := by
  have rep : ∀ v ∈ vs, Rep M ι v (M.ofVal ι v) := fun v hv => ⟨(hvs v hv).1, (hvs v hv).2, rfl⟩
  simp only [coreOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold Ctx.strict at e; split at e
  all_goals first | contradiction | (simp at *; done) | skip
  all_goals first
    | exact mkSet_rep h hι hvs (hc ▸ e)
    | exact not_rep e
    | exact neg_rep h e
    | exact conn_rep (of_decide_eq_true rfl) e
    | exact iff_rep e
    | exact eq2_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact neq_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact in_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact notin_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact arith_rep h (of_decide_eq_true rfl) e
    | (cases e; exact rep_tuple h hvs)
    | exact range_rep h e
    | exact domain_rep h (rep _ (.head _)) e
    | (rw [strict2_app] at e; exact app_rep h hι (rep _ (.head _)) (rep _ (.tail _ (.head _))) (hc ▸ e))

end

/-! ## Expressions -/

omit h in
/-- How `op` takes an operator of the fragment apart. -/
theorem op_shape (c : Ctx) {σ ρ o args} (hl : c.lookup ρ o = none) (ho : o ∈ coreOps) :
    c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args ∨
    (∃ p a b, o = "IF" ∧ args = [p, a, b] ∧
      c.op σ ρ o args = (do c.ev σ ρ (if ← guard (c.ev σ ρ p) then a else b))) ∨
    (∃ a v, (o = "=" ∨ o = "#") ∧ args = [a, v] ∧
      c.op σ ρ o args = if a.same v then pure (.bool (o == "=")) else predicate o <|
        bothOpen (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ v)) fun x y => do c.strict o (← [x, y].mapM c.force)) ∨
    (∃ a v, (o = "/\\" ∨ o = "\\/" ∨ o = "=>") ∧ args = [a, v] ∧
      c.op σ ρ o args = .bool <$> connective o (c.ev σ ρ a >>= asBool) (c.ev σ ρ v >>= asBool)) := by
  simp only [coreOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  unfold Ctx.op; rw [hl]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩
  all_goals first
    | (left; rfl)
    | (right; left; exact ⟨_, _, _, rfl, rfl, rfl⟩)
    | (right; right; left; exact ⟨_, _, by decide, rfl, rfl⟩)
    | (right; right; right; exact ⟨_, _, by decide, rfl, rfl⟩)

omit h in
theorem strictOp_ok {c : Ctx} {σ ρ o args v} (e : Ctx.op.strictOp c σ ρ o args = .ok v) :
    ∃ vs, args.mapM (fun a => operand o (c.ev σ ρ a)) = .ok vs ∧
      ((o = "app" ∧ c.strict o vs = .ok v) ∨ ∃ vs', vs.mapM c.force = .ok vs' ∧ c.strict o vs' = .ok v) := by
  unfold Ctx.op.strictOp at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  replace e := predicate_ok e
  rcases e1 : args.mapM (fun a => operand o (c.ev σ ρ a)) with _ | vs
  · rw [e1] at e; cases e
  rw [e1] at e
  simp only [bind, Except.bind] at e
  refine ⟨vs, rfl, ?_⟩
  split at e
  · rename_i ha; exact .inl ⟨by simpa using ha, e⟩
  · rcases e2 : vs.mapM c.force with _ | vs'
    · rw [e2] at e; cases e
    rw [e2] at e
    exact .inr ⟨vs', rfl, e⟩

omit h in
theorem force_ground (c : Ctx) {v : Val} (g : Ground v) : c.force v = pure v := by
  cases g <;> rfl

omit h in
theorem mapM_force (c : Ctx) : ∀ {vs : List Val}, (∀ v ∈ vs, Ground v) → vs.mapM c.force = .ok vs
  | [], _ => rfl
  | v :: vs, hg => by
    rw [List.mapM_cons, force_ground c (hg v (.head _)), mapM_force c fun u hu => hg u (.tail _ hu)]; rfl

omit h in
theorem lookup_none {O w n} (hw : w.defs = []) (ρ : Env) (x : _root_.String) :
    (tie O w n).lookup ρ x = ρ.lookup x := by
  unfold Ctx.lookup; rw [tie_w, hw]; cases ρ.lookup x <;> rfl

omit h in
theorem constant_ok {x : _root_.String} {v : Val} (hx : x ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"])
    (e : Ctx.constant x = .ok v) : x = "BOOLEAN" ∧ v = .set [.bool false, .bool true] := by
  unfold Ctx.constant at e
  split at e
  all_goals first
    | exact absurd (of_decide_eq_true rfl) hx
    | (cases e; exact ⟨rfl, rfl⟩)
    | (simp [unknown, throw, throwThe, MonadExceptOf.throw] at e)

theorem rep_BOOLEAN : Rep M ι (.set [.bool false, .bool true]) (M.enum [M.TRUE, M.FALSE]) := by
  refine ⟨.set (by simp; exact ⟨.bool _, .bool _⟩), wf_set.2 (by simp; exact ⟨by rw [Wf] <;> simp, by rw [Wf] <;> simp⟩), ?_⟩
  rw [ofVal_set, enum_eq_iff h]
  intro z; simp [or_comm]

/-- The expressions the theorem covers: literals, names (`BOOLEAN`, or
bound to values), the operators `coreOps`, and `\A`, `\E` over a set. -/
inductive Core : Expr → Prop
  | bool (b : Bool) : Core (.bool b)
  | int (k : _root_.Int) : Core (.int k)
  | str (s : _root_.String) : Core (.str s)
  | name {x : _root_.String} : x ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] → Core (.name x)
  | op {o : _root_.String} {args : List Expr} : o ∈ coreOps → (∀ a ∈ args, Core a) → Core (.op o args)
  | quant {b : Binder} {x : _root_.String} {s body : Expr} : (b = .all ∨ b = .ex) → x ∉ coreOps →
      Core s → Core body → Core (.bind b x s body)

omit h in
theorem Core.not_any {e : Expr} (c : Core e) : (e matches .name "$any") = false := by
  cases c with
  | name hx =>
    rename_i x
    by_cases e : x = "$any"
    · subst e; exact absurd (of_decide_eq_true rfl) hx
    · simp [e]
  | _ => rfl

section
variable {w : World} (hι : ∀ x y, ι x = ι y → x = y) (hw : w.defs = []) (hv : w.vars = []) (m : Moment U)
include hι hw hv

theorem eval_rep {n : _root_.Nat}
    (ih : ∀ σ ρ ρ' e v, EnvRep M ι ρ ρ' → Core e → (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {σ : St} {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι ρ ρ') (ce : Core e)
    (ev : (tie Oracle.exec w n).eval σ ρ e = .ok v) : Rep M ι v (M.den ρ' e m) := by
  cases ce with
  | bool b => unfold Ctx.eval at ev; cases ev; rw [den]; exact rep_bool b
  | int k => unfold Ctx.eval at ev; cases ev; rw [den]; exact rep_int k
  | str s' => unfold Ctx.eval at ev; cases ev; rw [den]; exact ⟨.str _, by rw [Wf] <;> simp, by simp⟩
  | name hx =>
    rename_i x
    simp only [Ctx.eval] at ev
    rw [lookup_none hw] at ev
    rcases hr.lookup x with ⟨h1, h2⟩ | ⟨v', u, h1, h2, r⟩
    · rw [h1] at ev
      simp only [tie_w, hv, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at ev
      obtain ⟨rfl, rfl⟩ := constant_ok hx ev
      rw [den, h2]; exact rep_BOOLEAN h
    · rw [h1] at ev; cases ev
      rw [den, h2]; exact r
  | op ho hargs =>
    rename_i o args
    have ⟨l1, l2⟩ := hr.lookup_op ho
    generalize hc : tie Oracle.exec w n = c at ih ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_none hw, l1]
    simp only [Ctx.eval] at ev
    have dn : M.den ρ' (.op o args) m = M.op o (args.map (M.den ρ' · m)) := by
      rw [den, l2]; simp only
      rw [prim_op (fun hm => by
          simp only [coreOps, List.mem_cons, List.not_mem_nil, or_false] at ho hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp at ho) _, denList_eq]
      simp only [List.map_map]; rfl
    rw [dn]
    rcases op_shape c (σ := σ) (args := args) hl ho with e1 | ⟨p, a, b, rfl, rfl, e1⟩ | ⟨a, b, ho', rfl, e1⟩ | ⟨a, b, ho', rfl, e1⟩
    · rw [e1] at ev
      obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
      have ⟨hg, hm⟩ := mapM_rep (g := fun a => M.den ρ' a m)
        (fun a ha v ea => ih σ ρ ρ' a v hr (hargs a ha) (operand_ok_iff.1 ea)) e2
      have e4 : c.strict o vs = .ok v := by
        rcases e3 with ⟨-, e3⟩ | ⟨vs', e3, e4⟩
        · exact e3
        · rw [mapM_force c fun v hv => (hg v hv).1] at e3; cases e3; exact e4
      rw [hm]; exact strict_rep h hι hc.symm ho hg e4
    · -- IF evaluates the branch it takes
      rw [e1] at ev
      rcases eg : guard (c.ev σ ρ p) with _ | bp
      · rw [eg] at ev; cases ev
      rw [eg] at ev; simp only [bind, Except.bind] at ev
      unfold guard at eg; replace eg := soft_ok eg
      rcases ep : c.ev σ ρ p with _ | vp
      · rw [ep] at eg; cases eg
      rw [ep] at eg; simp only [bind, Except.bind] at eg
      cases asBool_ok eg
      have rp := ih σ ρ ρ' p _ hr (hargs p (by simp)) ep
      show Rep M ι v (M.cond (M.den ρ' p m) (M.den ρ' a m) (M.den ρ' b m))
      rw [rp.2.2, ofVal_bool]
      cases bp
      · simp only [Bool.false_eq_true, ↓reduceIte] at ev ⊢
        rw [cond_neg not_holds_false]; exact ih σ ρ ρ' b v hr (hargs b (by simp)) ev
      · simp only [↓reduceIte] at ev ⊢
        rw [cond_pos rfl]; exact ih σ ρ ρ' a v hr (hargs a (by simp)) ev
    · -- `=` and `#`
      rw [e1] at ev
      split at ev
      · rename_i hs
        cases Expr.eq_of_same a hs
        cases ev
        rcases ho' with rfl | rfl
        · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
        · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
      replace ev := predicate_ok ev
      rcases bothOpen_eq (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ b))
        (fun x y => do c.strict o (← [x, y].mapM c.force)) with e2 | ⟨why, e2⟩
      · rw [e2] at ev
        rcases ea : operand o (c.ev σ ρ a) with _ | va
        · rw [ea] at ev; cases ev
        rcases eb : operand o (c.ev σ ρ b) with _ | vb
        · rw [ea, eb] at ev; cases ev
        rw [ea, eb] at ev; simp only [bind, Except.bind] at ev
        have ra := ih σ ρ ρ' a va hr (hargs a (by simp)) (operand_ok_iff.1 ea)
        have rb := ih σ ρ ρ' b vb hr (hargs b (by simp)) (operand_ok_iff.1 eb)
        rw [mapM_force c (by simp; exact ⟨ra.1, rb.1⟩)] at ev
        have := strict_rep h hι hc.symm ho (by simp; exact ⟨⟨ra.1, ra.2.1⟩, rb.1, rb.2.1⟩) ev
        simp only [List.map] at this ⊢; rw [ra.2.2, rb.2.2]; exact this
      · rw [e2] at ev; cases ev
    · -- `/\`, `\/`, `=>`: a side that decides one decides it
      rw [e1] at ev
      obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
      have side : ∀ d ∈ [a, b], ∀ b', (c.ev σ ρ d >>= asBool) = .ok b' →
          M.den ρ' d m = if b' then M.TRUE else M.FALSE := fun d hd b' eb => by
        rcases ed : c.ev σ ρ d with _ | vd
        · rw [ed] at eb; cases eb
        rw [ed] at eb; simp only [bind, Except.bind] at eb
        cases asBool_ok eb
        rw [(ih σ ρ ρ' d _ hr (hargs d hd) ed).2.2, ofVal_bool]
      simp only [List.map]
      exact rep_ofBool (connective_rep ho' (side a (by simp)) (side b (by simp)) ec)
  | quant hb hx cs cb =>
    rename_i b x s body
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    rcases es : c.ev σ ρ s with _ | S
    · rw [es] at ev; cases ev
    have rS := ih σ ρ ρ' s S hr cs es
    rw [es] at ev; simp only [bind, Except.bind] at ev
    rw [force_ground c rS.1] at ev; simp only [pure, Except.pure] at ev
    -- the body, of a member
    have test : ∀ u, Ground u → M.Wf ι u → ∀ bv, (c.ev σ ((x, .val u) :: ρ) body >>= asBool) = .ok bv →
        (M.holds (M.den ((x, .exp fun _ => M.ofVal ι u) :: ρ') body m) ↔ bv = true) := fun u gu wu bv eb => by
      rcases eu : c.ev σ ((x, .val u) :: ρ) body with _ | vu
      · rw [eu] at eb; cases eb
      rw [eu] at eb; simp only [bind, Except.bind] at eb
      cases asBool_ok eb
      exact holds_of_rep (ih σ _ _ body _ (.val hx ⟨gu, wu, rfl⟩ hr) cb eu)
    unfold Ctx.binder at ev
    have rS' := rS
    obtain ⟨gS, wS, eS⟩ := rS'
    rcases hb with rfl | rfl
    · simp only at ev
      simp only [den]
      split
      · exfalso; cases cs with | name hx' => exact absurd (of_decide_eq_true rfl) hx'
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases gS with
      | set gl =>
        rename_i l
        obtain ⟨r, er, rfl⟩ := bool_map_ok ev
        replace er := boolean_ok er
        refine rep_of_holds isBool_All ?_
        rw [holds_bAll, eS, ofVal_set]
        cases r
        · obtain ⟨mm, hm, em⟩ := allOf_false er
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
          simp only [Bool.false_eq_true, iff_false]
          intro hall
          have := hall (M.ofVal ι u) ((holds_mem_enum h).2 (List.mem_map_of_mem hu))
          rw [test u (gl u hu) (wf_set.1 wS u hu) false em] at this; simp at this
        · have hall := allOf_true er
          simp only [iff_true]
          intro z hz
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
          exact (test u (gl u hu) (wf_set.1 wS u hu) true (hall _ (List.mem_map_of_mem hu))).2 rfl
      | _ => simp [Ctx.all, boolean, unknown, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at ev
    · simp only at ev
      simp only [den]
      split
      · exfalso; cases cs with | name hx' => exact absurd (of_decide_eq_true rfl) hx'
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases gS with
      | set gl =>
        rename_i l
        obtain ⟨r, er, rfl⟩ := bool_map_ok ev
        replace er := boolean_ok er
        refine rep_of_holds isBool_Ex ?_
        rw [holds_bEx, eS, ofVal_set]
        cases r
        · have hall := anyOf_false er
          simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
          intro z hz
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
          rw [test u (gl u hu) (wf_set.1 wS u hu) false (hall _ (List.mem_map_of_mem hu))]; simp
        · obtain ⟨mm, hm, em⟩ := anyOf_true er
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
          simp only [iff_true]
          exact ⟨M.ofVal ι u, (holds_mem_enum h).2 (List.mem_map_of_mem hu),
            (test u (gl u hu) (wf_set.1 wS u hu) true em).2 rfl⟩
      | _ => simp [Ctx.any, Ctx.all, boolean, unknown, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at ev


/-- Where ref's evaluator gives a value of an expression of the fragment,
with its names bound to values, every model of TLAPS's axioms gives the
expression that value. -/
theorem ev_sound : ∀ (n : _root_.Nat) (σ : St) (ρ : Env) (ρ' : Scope U) (e : Expr) (v : Val),
    EnvRep M ι ρ ρ' → Core e → (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m)
  | 0, _, _, _, _, _, _, _, ev => by simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | n + 1, σ, ρ, ρ', e, v, hr, ce, ev => by
    change Val.canon <$> (tie Oracle.exec w n).eval σ ρ e = .ok v at ev
    rcases e1 : (tie Oracle.exec w n).eval σ ρ e with _ | v₀
    · rw [e1] at ev; cases ev
    rw [e1] at ev; cases ev
    have r := eval_rep h hι hw hv m (ev_sound n) hr ce e1
    have ⟨w', e'⟩ := canon_sound h r.1 r.2.1
    exact ⟨ground_of_canon _ (canon_canon _) (ground_canon _ (ground_of_Ground r.1)), w', by rw [e', r.2.2]⟩

end

end Ref.Spec.Model
