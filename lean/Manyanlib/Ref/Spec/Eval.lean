import Manyanlib.Ref.Spec.Equal
import Manyanlib.Ref.Spec.Den
import Manyanlib.Ref.Canon
import Manyanlib.Ref.Fragment

/-!
# Ref's values and operators, in every model

A value of ref's stands for an element of a model (`Rep`) where nothing
in it is kept unevaluated and its functions map no element twice; the
evaluator's order is the same element (`canon_sound`). Of values that
stand for their operands, the operators `coreOps` give what every model
of TLAPS's axioms gives (`strict_rep`). `Manyanlib/Ref/Spec/Correct.lean` lifts
this to expressions.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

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
   "+", "-", "*", "<", "<=", ">", ">=", "-.", "<<>>", "..", "DOMAIN", "app",
   "\\subseteq", "\\cup", "\\cap", "\\", "Len", "\\div", "%", "\\supseteq", "\\subset", "\\supset",
   "UNION", ":>", "@@"]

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
theorem prim_op {o : _root_.String} (ho : o ∉ ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED", "\\cdot"])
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

omit h in
theorem bind_ok {α β} {x : Ref.M α} {f : α → Ref.M β} {r : β} (e : x >>= f = .ok r) :
    ∃ a, x = .ok a ∧ f a = .ok r := by
  rcases x with _ | a
  · cases e
  · exact ⟨a, rfl, e⟩

omit h in
theorem filterAuxM_total {α} {p : α → Ref.M Bool} : ∀ {l acc : List α} {r}, List.filterAuxM p l acc = .ok r →
    ∀ v ∈ l, ∃ b, p v = .ok b
  | [], _, _, _, v, hv => nomatch hv
  | a :: l, acc, r, e, v, hv => by
    unfold List.filterAuxM at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨b, eb⟩
    · exact filterAuxM_total e v hv

omit h in
theorem filterM_total {α} {p : α → Ref.M Bool} {l r : List α} (e : l.filterM p = .ok r) :
    ∀ v ∈ l, ∃ b, p v = .ok b := by
  unfold List.filterM at e
  obtain ⟨r', e1, -⟩ := bind_ok e
  exact filterAuxM_total e1

omit h in
theorem filterAuxM_eq {α} {p : α → Ref.M Bool} {q : α → Bool} : ∀ {l acc : List α} {r : List α},
    (∀ v ∈ l, ∀ b, p v = .ok b → b = q v) → List.filterAuxM p l acc = .ok r → r = (l.filter q).reverse ++ acc
  | [], acc, r, _, e => by unfold List.filterAuxM at e; cases e; simp
  | a :: l, acc, r, hq, e => by
    unfold List.filterAuxM at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    rw [filterAuxM_eq (fun v hv => hq v (.tail _ hv)) e, hq a (.head _) b eb]
    cases hqa : q a <;> simp [List.filter_cons, hqa]

omit h in
/-- What `filterM` keeps, where each test answers as `q`. -/
theorem filterM_eq {α} {p : α → Ref.M Bool} {q : α → Bool} {l r : List α}
    (hq : ∀ v ∈ l, ∀ b, p v = .ok b → b = q v) (e : l.filterM p = .ok r) : r = l.filter q := by
  unfold List.filterM at e
  obtain ⟨r', e1, e⟩ := bind_ok e
  cases e
  rw [filterAuxM_eq hq e1]; simp

omit h in
theorem mapM_getElem {α β} {f : α → Ref.M β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    ∃ hl : r.length = l.length, ∀ i (hi : i < l.length), f l[i] = .ok (r[i]'(hl ▸ hi))
  | [], r, e => by cases e; exact ⟨rfl, fun _ hi => nomatch hi⟩
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    obtain ⟨r', er, e⟩ := bind_ok e
    cases e
    obtain ⟨hl, hr⟩ := mapM_getElem er
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => exact eb
    | succ i => exact hr i (by simpa using hi)

omit h in
theorem option_mapM_get {α β} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ i (hi : i < l.length) (hr : i < r.length), f l[i] = some r[i]
  | [], _, _, _, hi, _ => absurd hi (by simp)
  | a :: l, r, e, i, hi, hr => by
    rw [List.mapM_cons] at e
    rcases ea : f a with _ | b
    · simp [ea, bind, Option.bind] at e
    rcases el : l.mapM f with _ | r'
    · simp [ea, el, bind, Option.bind] at e
    simp only [ea, el, bind, Option.bind, pure, Option.some.injEq] at e
    subst e
    cases i with
    | zero => exact ea
    | succ i => exact option_mapM_get el i (by simpa using hi) (by simpa using hr)

omit h in
theorem option_mapM_some {α β} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r.length = l.length ∧ ∀ a ∈ l, ∃ b, f a = some b
  | [], r, e => by cases e; simp
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    rcases ea : f a with _ | b
    · simp [ea, bind, Option.bind] at e
    rcases el : l.mapM f with _ | r'
    · simp [ea, el, bind, Option.bind] at e
    simp only [ea, el, bind, Option.bind, pure, Option.some.injEq] at e
    subst e
    obtain ⟨h1, h2⟩ := option_mapM_some el
    refine ⟨by simp [h1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, ea⟩
    · exact h2 x hx

omit h in
theorem nodup_map_of_inj {α β} {f : α → β} (hf : ∀ a b, f a = f b → a = b) : ∀ {l : List α}, l.Nodup →
    (l.map f).Nodup
  | [], _ => .nil
  | a :: l, n => by
    rw [List.nodup_cons] at n
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by obtain ⟨b, hb, e⟩ := List.mem_map.1 hm; exact n.1 (hf _ _ e ▸ hb),
      nodup_map_of_inj hf n.2⟩

omit h in
/-- A list `n` long of elements no two equal holds all of another such
list's, if it holds all of it the other way. -/
theorem subset_of_nodup_length {K R : List U} (hR : R.Nodup) (hRK : R ⊆ K) (hl : K.length ≤ R.length) :
    K ⊆ R := fun k hk => Classical.byContradiction fun hn => by
  have := List.Nodup.length_le_of_subset (l₁ := k :: R) (List.nodup_cons.2 ⟨hn, hR⟩)
    (fun z hz => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hk
      · exact hRK hz)
  simp at this; omega

/-- A function whose keys are `1..n`, as `seq?` finds, is on `1..n`. -/
theorem seq_dom {g : List (Val × Val)} {l : List Val} (e : (Val.fcn g).seq? = some l) :
    M.DOMAIN (M.ofVal ι (.fcn g)) = M.intvl M.one (M.ofInt l.length) := by
  unfold Val.seq? at e
  obtain ⟨hlen, hk⟩ := option_mapM_some e
  simp only [List.length_range] at hlen
  rw [ofVal_fcn, DOMAIN_Fcn h, hlen, ← enum_seqDom h, enum_eq_iff h]
  have hR : ((List.range g.length).map fun i : _root_.Nat => M.ofInt ((i : _root_.Int) + 1)).Nodup :=
    nodup_map_of_inj (fun a b e => by have := ofInt_inj h e; omega) List.nodup_range
  have hRK : ((List.range g.length).map fun i : _root_.Nat => M.ofInt ((i : _root_.Int) + 1)) ⊆
      g.map fun p => M.ofVal ι p.1 := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b, hb⟩ := hk i hi
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 hb
    have hpg := List.mem_of_find?_eq_some hp
    have hpk := List.find?_some hp
    refine List.mem_map.2 ⟨p, hpg, ?_⟩
    obtain ⟨k, v⟩ := p
    cases k <;> simp at hpk
    simp only [ofVal_int, hpk]
  have hKR := subset_of_nodup_length hR hRK (by simp)
  intro z; exact ⟨fun hz => hKR hz, fun hz => hRK hz⟩

omit h in
/-- A sequence's `i`-th element is its function's at `i + 1`. -/
theorem seq_get {g : List (Val × Val)} {l : List Val} (e : (Val.fcn g).seq? = some l) {i : _root_.Nat}
    (hi : i < l.length) : (Val.int (i + 1 : _root_.Nat), l[i]) ∈ g := by
  unfold Val.seq? at e
  obtain ⟨hlen, -⟩ := option_mapM_some e
  simp only [List.length_range] at hlen
  have := option_mapM_get e i (by simp; omega) hi
  simp only [List.getElem_range] at this
  obtain ⟨⟨k, v⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 this
  have hpk := List.find?_some hp
  cases k <;> simp at hpk
  subst hpk
  exact List.mem_of_find?_eq_some hp

theorem seq_apply {g : List (Val × Val)} {l : List Val} (wg : M.Wf ι (.fcn g)) (e : (Val.fcn g).seq? = some l)
    {i : _root_.Nat} (hi : i < l.length) : M.fapply (M.ofVal ι (.fcn g)) (M.ofInt (i + 1)) = M.ofVal ι l[i] := by
  have hp := seq_get e hi
  have hk : M.ofInt ((i : _root_.Int) + 1) = M.ofVal ι (Val.int (i + 1 : _root_.Nat), l[i]).1 := by simp
  rw [hk, ofVal_fcn, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp)),
    lookup_ofVal (wf_fcn.1 wg).2 hp]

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
theorem strict2_subseteq : c.strict2 "\\subseteq" a b = .bool <$> c.all a (c.mem · b) := by
  unfold Ctx.strict2; rfl
theorem strict2_supseteq : c.strict2 "\\supseteq" a b = c.strict2 "\\subseteq" b a := by
  unfold Ctx.strict2; rfl
theorem strict2_subset : c.strict2 "\\subset" a b =
    (do pure (.bool ((← c.all a (c.mem · b)) && !(← c.eq a b)))) := by unfold Ctx.strict2; rfl
theorem strict2_supset : c.strict2 "\\supset" a b =
    (do pure (.bool ((← c.all b (c.mem · a)) && !(← c.eq a b)))) := by unfold Ctx.strict2; rfl
theorem strict2_cup : c.strict2 "\\cup" a b = match a, b with
    | .set x, .set y => c.mkSet (x ++ y)
    | _, _ => if a.isSet && b.isSet then pure (.lazy (.cup a b))
      else unknown "\\cup of a value whose elements TLA⁺ leaves open" := by unfold Ctx.strict2; rfl
theorem strict2_cap : c.strict2 "\\cap" a b = match a, b with
    | .set x, _ => do c.mkSet (← x.filterM (c.mem · b))
    | _, .set y => do c.mkSet (← y.filterM (c.mem · a))
    | _, _ => if a.isSet && b.isSet then pure (.lazy (.diff a (.lazy (.diff a b))))
      else unknown "\\cap of a value whose elements TLA⁺ leaves open" := by unfold Ctx.strict2; rfl
theorem strict2_setminus : c.strict2 "\\" a b = match a with
    | .set x => do if !b.isSet then unknown "\\ of a value whose elements TLA⁺ leaves open" else c.mkSet (← x.filterM fun v => (! ·) <$> c.mem v b)
    | _ => if a.isSet && b.isSet then pure (.lazy (.diff a b))
      else unknown "\\ of a value whose elements TLA⁺ leaves open" := by unfold Ctx.strict2; rfl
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
theorem strict2_div : c.strict2 "\\div" a b =
    (do (fun x y => (if y > 0 then pure (.int (x / y)) else undef "\\div by a number that is not positive" :
      Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_mod : c.strict2 "%" a b =
    (do (fun x y => (if y > 0 then pure (.int (x % y)) else undef "% by a number that is not positive" :
      Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_lt : c.strict2 "<" a b =
    (do (fun x y => (pure (.bool (decide (x < y))) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_gt : c.strict2 ">" a b =
    (do (fun x y => (pure (.bool (decide (x > y))) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict2_le : c.strict2 "<=" a b =
    (do (fun x y => (pure (.bool (decide (x ≤ y))) : Ref.M Val)) (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl
theorem strict1_domain : c.strict1 "DOMAIN" a = Ctx.domain a := by unfold Ctx.strict1; rfl
theorem strict1_len : c.strict1 "Len" a = (match a with
    | .str t => pure (.int t.length)
    | _ => do pure (.int (← Ctx.seqArg a).length)) := by unfold Ctx.strict1; rfl
theorem strict2_app : c.strict2 "app" a b = c.app a b := by unfold Ctx.strict2; rfl
theorem strict2_concat : c.strict2 "\\o" a b = (match a, b with
    | .str x, .str y => pure (.str (x ++ y))
    | _, _ => do pure (Ref.tuple ((← Ctx.seqArg a) ++ (← Ctx.seqArg b)))) := by unfold Ctx.strict2; rfl
theorem strict_subseq (s : Val) : c.strict "SubSeq" [s, a, b] = (do
    let m ← asInt a
    let n ← asInt b
    Ref.tuple <$> (List.range (1 + n - m).toNat).mapM fun (i : _root_.Nat) => part (c.app s (.int (i + m)))) := by
  unfold Ctx.strict; simp only [mapRange_eq, List.range_eq_range']
theorem strict1_tail : c.strict1 "Tail" a = (do
    match ← Ctx.seqArg a with
    | [] => undef "Tail of the empty sequence"
    | _ :: rest => pure (Ref.tuple rest)) := by unfold Ctx.strict1; rfl
theorem strict2_append : c.strict2 "Append" a b = (do pure (Ref.tuple ((← Ctx.seqArg a) ++ [b]))) := by
  unfold Ctx.strict2; rfl
theorem strict2_oneArg : c.strict2 ":>" a b = pure (.fcn [(a, b)]) := by unfold Ctx.strict2; rfl
theorem strict2_extend : c.strict2 "@@" a b = (match a, b with
    | .fcn f, .fcn g => do
      let rest ← g.filterM fun (k, _) => (! ·) <$> anyOf (f.map fun (k', _) => c.eq k k')
      pure (.fcn (f ++ rest))
    | _, _ => if a.isFcn && b.isFcn then unknown "@@ of a function not enumerated"
              else unknown "@@ of a value whose domain TLA⁺ leaves open") := by unfold Ctx.strict2; rfl
theorem strict1_union : c.strict1 "UNION" a = (do
    let members ← asSet a
    if !members.all Val.isSet then unknown "UNION of values whose elements TLA⁺ leaves open" else
    match members.mapM (fun m => match m with | .set l => some l | _ => none) with
    | some ls => c.mkSet ls.flatten
    | none => pure (.lazy (.union members))) := by unfold Ctx.strict1; rfl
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
variable {w : World} {n : _root_.Nat} (hι : M.Fresh ι)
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

omit hι in
theorem holds_less_ofInt {a b : _root_.Int} : M.holds (M.less (M.ofInt a) (M.ofInt b)) ↔ a < b := by
  rw [less_ofInt h]; split
  · exact ⟨fun _ => by assumption, fun _ => rfl⟩
  · exact ⟨fun e => absurd e M.falseE, fun e => absurd e ‹_›⟩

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
theorem bool_map_not_ok' {x : Ref.M Bool} {t : Bool} (e : (! ·) <$> x = .ok t) : ∃ t', x = .ok t' ∧ t = !t' := by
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
variable {w : World} {n : _root_.Nat} (hι : M.Fresh ι)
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

/-- `{v \in x : p(v)}`, `p` a test every model agrees with. -/
theorem filter_set_rep {x l : List Val} {p : Val → Ref.M Bool} {P : U → U} {r : Val}
    (hx : ∀ v ∈ x, Ground v ∧ M.Wf ι v) (hp : ∀ v ∈ x, ∀ t, p v = .ok t → (M.holds (P (M.ofVal ι v)) ↔ t = true))
    (el : x.filterM p = .ok l) (e : c.mkSet l = .ok r) : Rep M ι r (M.subsetOf (M.enum (x.map (M.ofVal ι))) P) := by
  have := mkSet_rep h hι (fun v hv => hx v ((filterM_ok el v).1 hv).1) (hc ▸ e)
  refine ⟨this.1, this.2.1, ?_⟩
  rw [← this.2.2]
  apply ext h; intro z
  rw [holds_mem_enum h, holds_mem_subsetOf h, holds_mem_enum h]
  constructor
  · rintro ⟨hz, hpz⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨t, et⟩ := filterM_total el u hu
    cases (hp u hu t et).1 hpz
    exact List.mem_map_of_mem ((filterM_ok el u).2 ⟨hu, et⟩)
  · intro hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    have := (filterM_ok el u).1 hu
    exact ⟨List.mem_map_of_mem this.1, (hp u this.1 true this.2).2 rfl⟩

omit hι hc in
theorem len_rep {a r : Val} (ra : Rep M ι a (M.ofVal ι a)) (e : c.strict1 "Len" a = .ok r) :
    Rep M ι r (M.op "Len" [M.ofVal ι a]) := by
  rw [strict1_len] at e
  show Rep M ι r (M.Len _)
  obtain ⟨ga, wa, -⟩ := ra
  cases ga with
  | str t =>
    cases e
    rw [ofVal_str, str, tuple_eq h, Len_seqOf h, List.length_map, String.length_toList]
    exact rep_int _
  | @fcn g =>
    obtain ⟨l, el, e⟩ := bind_ok e
    cases e
    unfold Ctx.seqArg at el
    rcases hs : (Val.fcn g).seq? with _ | l'
    · rw [hs] at el
      obtain ⟨_, _, el⟩ := bind_ok el
      simp [undef, throw, throwThe, MonadExceptOf.throw] at el
    · rw [hs] at el
      cases el
      rw [Len_of_DOMAIN h (seq_dom h hs)]
      exact rep_int _
  | _ =>
    obtain ⟨l, el, e⟩ := bind_ok e
    unfold Ctx.seqArg at el
    simp only [Val.seq?] at el
    obtain ⟨_, _, el⟩ := bind_ok el
    simp [undef, throw, throwThe, MonadExceptOf.throw] at el

theorem cup_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\cup" a b = .ok r) : Rep M ι r (M.op "\\cup" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_cup] at e
  show Rep M ι r (M.union _ _)
  obtain ⟨ga, wa, -⟩ := ra
  obtain ⟨gb, wb, -⟩ := rb
  cases ga with
  | @set x gx =>
    cases gb with
    | @set y gy =>
      have := mkSet_rep h hι (fun v hv => by
        rcases List.mem_append.1 hv with hv | hv
        · exact ⟨gx v hv, wf_set.1 wa v hv⟩
        · exact ⟨gy v hv, wf_set.1 wb v hv⟩) (hc ▸ e)
      refine ⟨this.1, this.2.1, ?_⟩
      rw [← this.2.2]
      apply ext h; intro z
      rw [holds_mem_union h, ofVal_set, ofVal_set, holds_mem_enum h, holds_mem_enum h, holds_mem_enum h,
        List.map_append, List.mem_append]
    | _ => simp [Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | _ => simp [Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e

theorem cap_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\cap" a b = .ok r) : Rep M ι r (M.op "\\cap" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_cap] at e
  show Rep M ι r (M.subsetOf _ _)
  have side : ∀ {x : List Val} {B : Val}, Ground (.set x) → M.Wf ι (.set x) → Rep M ι B (M.ofVal ι B) →
      (do c.mkSet (← x.filterM (c.mem · B))) = .ok r →
      Rep M ι r (M.subsetOf (M.ofVal ι (.set x)) fun z => M.mem z (M.ofVal ι B)) := fun gx wx rB e => by
    obtain ⟨l, el, e⟩ := bind_ok e
    have hx : ∀ v ∈ _, Ground v ∧ M.Wf ι v := fun v hv => by
      cases gx with | set g => exact ⟨g v hv, wf_set.1 wx v hv⟩
    rw [ofVal_set]
    exact filter_set_rep h hι hc hx
      (fun v hv t et => holds_of_rep (mem_rep h hι ⟨(hx v hv).1, (hx v hv).2, rfl⟩ rB (hc ▸ et))) el e
  obtain ⟨ga, wa, -⟩ := ra
  cases ga with
  | set gx => exact side (.set gx) wa rb e
  | _ =>
    obtain ⟨gb, wb, -⟩ := rb
    cases gb with
    | set gy =>
      have := side (.set gy) wb ⟨by constructor <;> assumption, wa, rfl⟩ e
      refine ⟨this.1, this.2.1, ?_⟩
      rw [← this.2.2]
      apply ext h; intro z
      rw [holds_mem_subsetOf h, holds_mem_subsetOf h, and_comm]
    | _ => simp [Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e

theorem setminus_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\" a b = .ok r) : Rep M ι r (M.op "\\" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_setminus] at e
  show Rep M ι r (M.subsetOf _ _)
  obtain ⟨ga, wa, -⟩ := ra
  cases ga with
  | @set x gx =>
    dsimp only at e
    have hx : ∀ v ∈ x, Ground v ∧ M.Wf ι v := fun v hv => ⟨gx v hv, wf_set.1 wa v hv⟩
    split at e
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
    obtain ⟨l, el, e⟩ := bind_ok e
    have := filter_set_rep h hι hc (P := fun z => M.notin z (M.ofVal ι b)) hx
      (fun v hv t et => by
        obtain ⟨t', et', rfl⟩ := bool_map_not_ok' et
        have := holds_of_rep (mem_rep h hι ⟨(hx v hv).1, (hx v hv).2, rfl⟩ rb (hc ▸ et'))
        show M.holds (M.not _) ↔ _
        rw [holds_not, this]; cases t' <;> simp) el e
    rwa [ofVal_set]
  | _ => simp [Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e

theorem subseteq_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\subseteq" a b = .ok r) : Rep M ι r (M.op "\\subseteq" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_subseteq] at e
  obtain ⟨t, et, rfl⟩ := bool_map_ok e
  show Rep M ι _ (M.bAll _ _)
  cases ra.1 with
  | @set x g =>
    have hx : ∀ v ∈ x, Ground v ∧ M.Wf ι v := fun v hv => ⟨g v hv, wf_set.1 ra.2.1 v hv⟩
    unfold Ctx.all at et
    refine rep_of_holds isBool_All ?_
    rw [holds_bAll, ofVal_set, strictAll_ok et]
    constructor
    · intro hall u hu
      obtain ⟨t', et'⟩ := strictAll_total et u hu
      have := holds_of_rep (mem_rep h hι ⟨(hx u hu).1, (hx u hu).2, rfl⟩ rb (hc ▸ et'))
      rw [et', this.1 (hall _ ((holds_mem_enum h).2 (List.mem_map_of_mem hu)))]
    · intro hall z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
      obtain ⟨t', et'⟩ := strictAll_total et u hu
      have := holds_of_rep (mem_rep h hι ⟨(hx u hu).1, (hx u hu).2, rfl⟩ rb (hc ▸ et'))
      rw [hall u hu] at et'; cases et'
      exact this.2 rfl
  | _ => simp [Ctx.all, unknown, throw, throwThe, MonadExceptOf.throw] at et

omit hι hc in
theorem arith_rep {o : _root_.String} (ho : o ∈ ["+", "-", "*", "<", ">", "<=", ">=", "\\div", "%"]) {a b r : Val}
    (e : c.strict2 o a b = .ok r) : Rep M ι r (M.op o [M.ofVal ι a, M.ofVal ι b]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · rw [strict2_div] at e; obtain ⟨x, y, rfl, rfl, e'⟩ := ints_ok e
    split at e'
    · cases e'; show Rep M ι _ (M.div _ _); rw [ofVal_int, ofVal_int, div_ofInt h _ _ (by omega)]; exact rep_int _
    · simp [undef, throw, throwThe, MonadExceptOf.throw] at e'
  · rw [strict2_mod] at e; obtain ⟨x, y, rfl, rfl, e'⟩ := ints_ok e
    split at e'
    · cases e'; show Rep M ι _ (M.mod _ _); rw [ofVal_int, ofVal_int, mod_ofInt h _ _ (by omega)]; exact rep_int _
    · simp [undef, throw, throwThe, MonadExceptOf.throw] at e'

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

theorem supseteq_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\supseteq" a b = .ok r) : Rep M ι r (M.op "\\supseteq" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_supseteq] at e; exact subseteq_rep h hι hc rb ra e

/-- `\subset` and `\supset`: `\subseteq` one way, and not `=`. -/
theorem strictSubset_rep {a b : Val} {A B E : U} {x y : Bool} (ra : Rep M ι a A) (rb : Rep M ι b B)
    (ex : c.all a (c.mem · b) = .ok x) (re : Rep M ι (.bool y) E) (hE : M.holds E ↔ A = B) :
    Rep M ι (.bool (x && !y)) (M.conj (M.subset A B) (M.not (M.eq A B))) := by
  have rs := subseteq_rep h hι hc ⟨ra.1, ra.2.1, rfl⟩ ⟨rb.1, rb.2.1, rfl⟩
    (show c.strict2 "\\subseteq" a b = .ok (.bool x) by rw [strict2_subseteq, ex]; rfl)
  rw [← ra.2.2, ← rb.2.2] at rs
  replace rs : Rep M ι (.bool x) (M.subset A B) := rs
  refine rep_of_holds isBool_conj ?_
  rw [holds_conj, holds_not, holds_of_rep rs, holds_eq, ← hE, holds_of_rep re]
  cases x <;> cases y <;> simp

theorem subset_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\subset" a b = .ok r) : Rep M ι r (M.op "\\subset" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_subset] at e
  obtain ⟨x, ex, e⟩ := bind_ok e
  obtain ⟨y, ey, e⟩ := bind_ok e
  cases e
  exact strictSubset_rep h hι hc ra rb ex (eq_rep h hι ra rb (hc ▸ ey)) holds_eq

theorem supset_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\supset" a b = .ok r) : Rep M ι r (M.op "\\supset" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_supset] at e
  obtain ⟨x, ex, e⟩ := bind_ok e
  obtain ⟨y, ey, e⟩ := bind_ok e
  cases e
  exact strictSubset_rep h hι hc rb ra ex (eq_rep h hι ra rb (hc ▸ ey)) (holds_eq.trans eq_comm)

omit h hι hc in
theorem sets_of : ∀ {x : List Val}, (∀ v ∈ x, Ground v) → x.all Val.isSet = true →
    ∃ ls, x = ls.map .set ∧ x.mapM (fun m => match m with | .set l => some l | _ => none) = some ls
  | [], _, _ => ⟨[], rfl, rfl⟩
  | v :: x, g, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨ls, rfl, e⟩ := sets_of (fun u hu => g u (.tail _ hu)) hs.2
    cases g v (.head _) with
    | set => exact ⟨_ :: ls, rfl, by simp [List.mapM_cons, e]⟩
    | _ => simp [Val.isSet] at hs

theorem union_rep {a r : Val} (ra : Rep M ι a (M.ofVal ι a)) (e : c.strict1 "UNION" a = .ok r) :
    Rep M ι r (M.op "UNION" [M.ofVal ι a]) := by
  rw [strict1_union] at e
  show Rep M ι r (M.UNION _)
  obtain ⟨ga, wa, -⟩ := ra
  cases ga with
  | @set x gx =>
    simp only [asSet, pure, Except.pure, bind, Except.bind] at e
    split at e
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
    rename_i hs
    obtain ⟨ls, rfl, hm⟩ := sets_of gx (by simpa using hs)
    rw [hm] at e
    have hu : ∀ u ∈ ls.flatten, Ground u ∧ M.Wf ι u := fun u hu => by
      obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
      have hl' : Val.set l ∈ ls.map Val.set := List.mem_map_of_mem hl
      cases gx _ hl' with
      | set g => exact ⟨g u hu, wf_set.1 (wf_set.1 wa _ hl') u hu⟩
    have := mkSet_rep h hι hu (hc ▸ e)
    refine ⟨this.1, this.2.1, ?_⟩
    rw [← this.2.2]
    apply ext h; intro z
    rw [holds_mem_UNION h, ofVal_set, holds_mem_enum h, List.mem_map]
    simp only [holds_mem_enum h, List.map_map, List.mem_map, List.mem_flatten, Function.comp_def, ofVal_set]
    constructor
    · rintro ⟨B, ⟨l, hl, rfl⟩, hz⟩
      obtain ⟨u, hu, eu⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
      exact ⟨u, ⟨l, hl, hu⟩, eu⟩
    · rintro ⟨u, ⟨l, hl, hu⟩, rfl⟩
      exact ⟨_, ⟨l, hl, rfl⟩, (holds_mem_enum h).2 (List.mem_map_of_mem hu)⟩
  | _ => simp [asSet, bind, Except.bind, unknown, throw, throwThe, MonadExceptOf.throw] at e

omit hι hc in
/-- What `seqArg` takes apart is a sequence, of its elements. -/
theorem seqArg_rep {a : Val} {l : List Val} (ga : Ground a) (wa : M.Wf ι a) (e : Ctx.seqArg a = .ok l) :
    (∀ v ∈ l, Ground v ∧ M.Wf ι v) ∧ M.Len (M.ofVal ι a) = M.ofInt (l.map (M.ofVal ι)).length ∧
    ∀ i (hi : i < (l.map (M.ofVal ι)).length), M.fapply (M.ofVal ι a) (M.ofInt (i + 1)) = (l.map (M.ofVal ι))[i] := by
  unfold Ctx.seqArg at e
  rcases hs : a.seq? with _ | l'
  · rw [hs] at e
    obtain ⟨_, _, e⟩ := bind_ok e
    split at e <;> simp [bind, Except.bind, undef, unknown, throw, throwThe, MonadExceptOf.throw] at e
  rw [hs] at e; cases e
  cases ga with
  | @fcn g hk hv =>
    refine ⟨fun v hv' => ?_, by rw [List.length_map, Len_of_DOMAIN h (seq_dom h hs)], fun i hi => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv'
      have hp := seq_get hs hi
      exact ⟨hv _ hp, ((wf_fcn.1 wa).1 _ hp).2⟩
    · rw [List.getElem_map]; exact seq_apply h wa hs (by simpa using hi)
  | _ => simp [Val.seq?] at hs

omit hι hc in
theorem concat_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "\\o" a b = .ok r) : Rep M ι r (M.concat (M.ofVal ι a) (M.ofVal ι b)) := by
  rw [strict2_concat] at e
  obtain ⟨ga, wa, -⟩ := ra
  obtain ⟨gb, wb, -⟩ := rb
  have chars : ∀ t : _root_.String, M.ofVal ι (.str t) = M.seqOf (t.toList.map fun c =>
      M.char (M.numeral (c.toNat / 16)) (M.numeral (c.toNat % 16))) := fun t => by
    rw [ofVal_str, str, tuple_eq h]
  have gen : ∀ {l₁ l₂ : List Val}, Ctx.seqArg a = .ok l₁ → Ctx.seqArg b = .ok l₂ →
      Rep M ι (Ref.tuple (l₁ ++ l₂)) (M.concat (M.ofVal ι a) (M.ofVal ι b)) := fun e1 e2 => by
    obtain ⟨g1, n1, f1⟩ := seqArg_rep h ga wa e1
    obtain ⟨g2, n2, f2⟩ := seqArg_rep h gb wb e2
    have r := rep_tuple h (vs := _ ++ _) fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact g1 v hv
      · exact g2 v hv
    rw [concat_seqOf h n1 f1 n2 f2, ← List.map_append, ← tuple_eq h]; exact r
  split at e
  · cases e
    rename_i x y
    refine ⟨.str _, by rw [Wf] <;> simp, ?_⟩
    rw [chars, chars, chars, concat_seqOf h (seqOf_Len_apply h _).1 (seqOf_Len_apply h _).2
      (seqOf_Len_apply h _).1 (seqOf_Len_apply h _).2]
    simp
  · obtain ⟨l₁, e1, e⟩ := bind_ok e
    obtain ⟨l₂, e2, e⟩ := bind_ok e
    cases e
    exact gen e1 e2

omit hι hc in
theorem tail_rep {a r : Val} (ra : Rep M ι a (M.ofVal ι a)) (e : c.strict1 "Tail" a = .ok r) :
    Rep M ι r (M.tail (M.ofVal ι a)) := by
  rw [strict1_tail] at e
  obtain ⟨l, e1, e⟩ := bind_ok e
  obtain ⟨g1, n1, f1⟩ := seqArg_rep h ra.1 ra.2.1 e1
  match l, e, g1, n1, f1 with
  | [], e, _, _, _ => simp [undef, throw, throwThe, MonadExceptOf.throw] at e
  | x :: rest, e, g1, n1, f1 =>
    cases e
    rw [List.map_cons] at n1 f1
    rw [tail_seqOf h n1 f1, ← tuple_eq h]
    exact rep_tuple h fun v hv => g1 v (.tail _ hv)

theorem subseq_rep {s a b r : Val} (rs : Rep M ι s (M.ofVal ι s)) (e : c.strict "SubSeq" [s, a, b] = .ok r) :
    Rep M ι r (M.subseq (M.ofVal ι s) (M.ofVal ι a) (M.ofVal ι b)) := by
  rw [strict_subseq] at e
  obtain ⟨m, em, -⟩ := bind_ok e
  cases asInt_ok em
  simp only [asInt, pure, Except.pure, bind, Except.bind] at e
  obtain ⟨n, en, -⟩ := bind_ok e
  cases asInt_ok en
  simp only at e
  rcases ev : (List.range (1 + n - m).toNat).mapM fun (i : _root_.Nat) => part (c.app s (.int (i + m))) with _ | vs
  · rw [ev] at e; cases e
  rw [ev] at e; cases e
  obtain ⟨hl, hv⟩ := mapM_getElem ev
  have rv : ∀ i (hi : i < vs.length), Rep M ι vs[i] (M.fapply (M.ofVal ι s) (M.ofInt (i + m))) := fun i hi => by
    have := hv i (by simpa [← hl] using hi)
    simp only [List.getElem_range] at this
    have r := app_rep h hι rs ⟨.int _, by rw [Wf] <;> simp, rfl⟩ (hc ▸ soft_ok this)
    rwa [ofVal_int] at r
  have g : ∀ v ∈ vs, Ground v ∧ M.Wf ι v := fun v hv' => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv'
    exact ⟨(rv i hi).1, (rv i hi).2.1⟩
  rw [ofVal_int, ofVal_int, subseq_seqOf h (l := vs.map (M.ofVal ι)) (by simpa using hl)
    fun i hi => by rw [List.getElem_map]; exact (rv i (by simpa using hi)).2.2, ← tuple_eq h]
  exact rep_tuple h g

omit hι hc in
theorem append_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "Append" a b = .ok r) : Rep M ι r (M.concat (M.ofVal ι a) (M.tuple [M.ofVal ι b])) := by
  rw [strict2_append] at e
  obtain ⟨l₁, e1, e⟩ := bind_ok e
  cases e
  obtain ⟨g1, n1, f1⟩ := seqArg_rep h ra.1 ra.2.1 e1
  have r := rep_tuple h (vs := l₁ ++ [b]) fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · exact g1 v hv
    · simp at hv; subst hv; exact ⟨rb.1, rb.2.1⟩
  rw [tuple_eq h, show [M.ofVal ι b] = [b].map (M.ofVal ι) from rfl,
    concat_seqOf h n1 f1 (seqOf_Len_apply h _).1 (seqOf_Len_apply h _).2, ← List.map_append, ← tuple_eq h]
  exact r

omit hι hc in
theorem oneArg_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 ":>" a b = .ok r) : Rep M ι r (M.op ":>" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_oneArg] at e; cases e
  refine ⟨.fcn (fun p hp => ?_) (fun p hp => ?_) (fun p hp q hq _ => ?_), wf_fcn.2 ⟨fun p hp => ?_, by simp⟩, ?_⟩
  · simp only [List.mem_singleton] at hp; subst hp; exact ra.1
  · simp only [List.mem_singleton] at hp; subst hp; exact rb.1
  · simp only [List.mem_singleton] at hp hq; subst hp hq; exact feq_refl rb.1
  · simp only [List.mem_singleton] at hp; subst hp; exact ⟨ra.2.1, rb.2.1⟩
  · show M.Fcn (M.enum [M.ofVal ι a]) (fun _ => M.ofVal ι b) = _
    rw [ofVal_fcn]
    apply Fcn_congr h; intro z hz
    simp only [List.map_cons, List.map_nil, holds_mem_enum h, List.mem_singleton] at hz ⊢
    subst hz
    exact (lookup_ofVal (g := [(a, b)]) (by simp) (.head _)).symm

/-- `f @@ g`'s graph: `f`'s, then the pairs of `g` whose keys ref finds
apart from all of `f`'s. -/
theorem extend_rep {a b r : Val} (ra : Rep M ι a (M.ofVal ι a)) (rb : Rep M ι b (M.ofVal ι b))
    (e : c.strict2 "@@" a b = .ok r) : Rep M ι r (M.op "@@" [M.ofVal ι a, M.ofVal ι b]) := by
  rw [strict2_extend] at e
  obtain ⟨ga, wa, -⟩ := ra
  obtain ⟨gb, wb, -⟩ := rb
  cases ga with
  | @fcn f fk fv ff =>
    cases gb with
    | @fcn g gk gv gf =>
      obtain ⟨rest, er, e⟩ := bind_ok e
      cases e
      have wf := wf_fcn.1 wa
      have wg := wf_fcn.1 wb
      -- the test `filterM` makes of a pair of `g`: its key apart from all of `f`'s
      have test : ∀ q ∈ g, ∀ t, (match q with | (k, _) => (! ·) <$> anyOf (f.map fun (k', _) => c.eq k k') : Ref.M Bool) = .ok t →
          (t = true ↔ ∀ p ∈ f, M.ofVal ι q.1 ≠ M.ofVal ι p.1) := by
        intro q hq t et
        obtain ⟨k, v⟩ := q
        obtain ⟨u, eu, et⟩ := bind_ok et
        cases et
        cases u
        · simp only [Bool.not_false, true_iff]
          intro p hp
          have := anyOf_false eu _ (List.mem_map_of_mem (f := fun (x : Val × Val) => c.eq k x.1) hp)
          exact fun eq => by
            have := (eq_sound h hι w n (gk _ hq) (fk p hp) (wg.1 _ hq).1 (wf.1 p hp).1 (hc ▸ this)).2 eq
            cases this
        · simp only [Bool.not_true, Bool.false_eq_true, false_iff, Classical.not_forall, Classical.not_not]
          obtain ⟨m, hm, em⟩ := anyOf_true eu
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
          exact ⟨p, hp, (eq_sound h hι w n (gk _ hq) (fk p hp) (wg.1 _ hq).1 (wf.1 p hp).1 (hc ▸ em)).1 rfl⟩
      have inRest : ∀ q, q ∈ rest ↔ q ∈ g ∧ ∀ p ∈ f, M.ofVal ι q.1 ≠ M.ofVal ι p.1 := fun q => by
        rw [filterM_ok er q]
        constructor
        · rintro ⟨hq, et⟩; exact ⟨hq, (test q hq true et).1 rfl⟩
        · rintro ⟨hq, ha⟩
          obtain ⟨t, et⟩ := filterM_total er q hq
          cases (test q hq t et).2 ha
          exact ⟨hq, et⟩
      have sub : rest.Sublist g := by
        classical
        rw [filterM_eq (q := fun q => decide (q ∈ rest)) (fun q hq t et => by
          cases t with
          | true => exact (decide_eq_true ((filterM_ok er q).2 ⟨hq, et⟩)).symm
          | false => exact (decide_eq_false fun hm => by
              have := ((filterM_ok er q).1 hm).2; rw [et] at this; cases this).symm) er]
        exact List.filter_sublist
      have nd : ((f ++ rest).map fun p => M.ofVal ι p.1).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨wf.2, (sub.map _).nodup wg.2, fun x hx y hy exy => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact (inRest q).1 hq |>.2 p hp exy.symm
      have mem : ∀ p ∈ f ++ rest, p ∈ f ∨ p ∈ g := fun p hp =>
        (List.mem_append.1 hp).imp id fun hp => ((inRest p).1 hp).1
      refine ⟨.fcn (fun p hp => (mem p hp).elim (fk p) (gk p)) (fun p hp => (mem p hp).elim (fv p) (gv p))
        (fun p hp q hq fe => ?_), wf_fcn.2 ⟨fun p hp => (mem p hp).elim (wf.1 p) (wg.1 p), nd⟩, ?_⟩
      · rcases List.mem_append.1 hp with hp | hp <;> rcases List.mem_append.1 hq with hq | hq
        · exact ff p hp q hq fe
        · exact absurd (feq_sound h (wf.1 p hp).1 (wg.1 q ((inRest q).1 hq).1).1 fe).symm (((inRest q).1 hq).2 p hp)
        · exact absurd (feq_sound h (wg.1 p ((inRest p).1 hp).1).1 (wf.1 q hq).1 fe) (((inRest p).1 hp).2 q hq)
        · exact gf p ((inRest p).1 hp).1 q ((inRest q).1 hq).1 fe
      · show M.extend _ _ = _
        simp only [extend, ofVal_fcn, DOMAIN_Fcn h]
        have hdom : M.union (M.enum (f.map fun p => M.ofVal ι p.1)) (M.enum (g.map fun p => M.ofVal ι p.1)) =
            M.enum ((f ++ rest).map fun p => M.ofVal ι p.1) := by
          apply ext h; intro z
          rw [holds_mem_union h, holds_mem_enum h, holds_mem_enum h, holds_mem_enum h, List.map_append, List.mem_append]
          constructor
          · rintro (hz | hz)
            · exact .inl hz
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
              by_cases ha : ∀ p ∈ f, M.ofVal ι q.1 ≠ M.ofVal ι p.1
              · exact .inr (List.mem_map_of_mem ((inRest q).2 ⟨hq, ha⟩))
              · simp only [Classical.not_forall, Classical.not_not] at ha
                obtain ⟨p, hp, ep⟩ := ha
                exact .inl (ep ▸ List.mem_map_of_mem hp)
          · rintro (hz | hz)
            · exact .inl hz
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
              exact .inr (List.mem_map_of_mem ((inRest q).1 hq).1)
        rw [hdom]
        apply Fcn_congr h; intro z hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
        rw [lookup_ofVal nd hp]
        rcases List.mem_append.1 hp with hp' | hp'
        · rw [cond_pos ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp')),
            Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem hp')), lookup_ofVal wf.2 hp']
        · have hq := (inRest p).1 hp'
          rw [cond_neg (fun hm => by
              obtain ⟨p', hp'', ep⟩ := List.mem_map.1 ((holds_mem_enum h).1 hm)
              exact hq.2 p' hp'' ep.symm),
            Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem hq.1)), lookup_ofVal wg.2 hq.1]
    | _ => (try simp only at e) <;> (split at e <;> cases e)
  | _ => cases b <;> (try simp only at e) <;> (split at e <;> cases e)

/-- The strict operators the theorem covers, of values that stand for their operands. -/
theorem strict_rep {o : _root_.String} {vs : List Val} {r : Val} (ho : o ∈ coreOps)
    (hvs : ∀ v ∈ vs, Ground v ∧ M.Wf ι v)
    (e : c.strict o vs = .ok r) : Rep M ι r (M.op o (vs.map (M.ofVal ι))) := by
  have rep : ∀ v ∈ vs, Rep M ι v (M.ofVal ι v) := fun v hv => ⟨(hvs v hv).1, (hvs v hv).2, rfl⟩
  simp only [coreOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    | exact subseteq_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact cup_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact cap_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact setminus_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact len_rep h (rep _ (.head _)) e
    | exact supseteq_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact subset_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact supset_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact union_rep h hι hc (rep _ (.head _)) e
    | exact oneArg_rep h (rep _ (.head _)) (rep _ (.tail _ (.head _))) e
    | exact extend_rep h hι hc (rep _ (.head _)) (rep _ (.tail _ (.head _))) e

end

end Manyanlib.Ref.Spec.Model
