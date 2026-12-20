import Manyanlib.Ref.Sem

/-!
# Sequences, as the Sequences module defines them

The evaluator computes a sequence's operators directly: `Append(s, e)` is
the tuple of `s`'s elements and `e`. The Sequences module defines each by
its domain and what it maps to, `Append(s, e) == [i \in 1..(Len(s) + 1) |->
IF i <= Len(s) THEN s[i] ELSE e]`. This proves the evaluator's are the
module's: a tuple of `n` elements has the domain `1..n` and maps `i` to
its `i`-th, and each operator's result maps each `i` as the module says,
whatever the oracle. Outside the domain, application is `undef`.
-/
namespace Manyanlib.Ref

variable {O : Oracle} {w : World} {n : Nat}

/-- A tuple's graph from index `k + 1` on. -/
def graphFrom : Nat → List Val → List (Val × Val)
  | _, [] => []
  | k, v :: l => (.int (k + 1 : Nat), v) :: graphFrom (k + 1) l

theorem graphFrom_eq : ∀ (l : List Val) (k : Nat),
    ((List.range' k l.length).map fun i => Val.int (i + 1 : Nat)).zip l = graphFrom k l
  | [], _ => rfl
  | v :: l, k => by
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons, graphFrom]
    rw [graphFrom_eq l (k + 1)]

theorem tuple_graph (l : List Val) : tuple l = .fcn (graphFrom 0 l) := by
  rw [tuple, List.range_eq_range', graphFrom_eq]

/-- Integers are compared as integers, at any depth past the first. -/
theorem eq_int (i j : Int) : (tie O w (n + 1)).eq (.int i) (.int j) = .ok (i == j) := rfl

theorem lookupIn_graph (i : Int) : ∀ (l : List Val) (k : Nat),
    (tie O w (n + 1)).lookupIn (.int i) (graphFrom k l) =
      if h : (k : Int) < i ∧ i ≤ k + l.length then .ok (l[(i - k - 1).toNat]'(by omega))
      else undef "a function applied outside its domain"
  | [], k => by
    rw [graphFrom, Ctx.lookupIn]
    simp only [List.length_nil]
    split
    · omega
    · rfl
  | v :: l, k => by
    rw [graphFrom, Ctx.lookupIn, eq_int]
    by_cases hi : i = (k + 1 : Nat)
    · subst hi
      split
      · simp [bind, Except.bind, pure, Except.pure]
      · simp at *; omega
    · have hb : (i == ((k + 1 : Nat) : Int)) = false := by simpa using hi
      simp only [hb, bind, Except.bind, Bool.false_eq_true, ite_false]
      rw [lookupIn_graph i l (k + 1)]
      simp only [List.length_cons]
      push_cast
      split <;> split
      · have : (i - k - 1).toNat = (i - (k + 1 : Nat) - 1).toNat + 1 := by push_cast; omega
        simp [this]
      · omega
      · omega
      · rfl

/-- `s[i]`: a tuple maps each of `1..Len(s)` to its element there; any
other `i` is outside its domain. -/
theorem app_tuple (l : List Val) (i : Int) :
    (tie O w (n + 2)).app (tuple l) (.int i) =
      if h : 1 ≤ i ∧ i ≤ l.length then .ok (l[(i - 1).toNat]'(by omega))
      else undef "a function applied outside its domain" := by
  show (tie O w (n + 1)).apply (tuple l) (.int i) = _
  rw [tuple_graph, Ctx.apply, lookupIn_graph]
  split <;> split
  · simp
  · omega
  · omega
  · rfl

theorem find_graph (i : Nat) (p : Val × Val → Bool) (hp : ∀ (j : Nat) v, p (.int (j + 1 : Nat), v) = (j == i)) :
    ∀ (l : List Val) (k : Nat), (graphFrom k l).find? p =
      if h : k ≤ i ∧ i < k + l.length then some (.int (i + 1 : Nat), l[i - k]'(by omega)) else none
  | [], k => by simp [graphFrom]
  | v :: l, k => by
    rw [graphFrom, List.find?_cons, hp]
    by_cases hi : k = i
    · subst hi; simp
    · simp only [beq_false_of_ne hi, find_graph i p hp l (k + 1), List.length_cons]
      split <;> split
      · have : i - k = i - (k + 1) + 1 := by omega
        simp [this]
      · omega
      · omega
      · rfl

theorem mapM_range' (f : Nat → Option Val) : ∀ (l : List Val) (k : Nat),
    (∀ i (h : i < l.length), f (k + i) = some l[i]) → (List.range' k l.length).mapM f = some l
  | [], _, _ => rfl
  | v :: l, k, h => by
    have h0 := h 0 (by simp)
    rw [Nat.add_zero] at h0
    rw [List.length_cons, List.range'_succ, List.mapM_cons, h0,
      mapM_range' f l (k + 1) fun i hi => by rw [show k + 1 + i = k + (i + 1) by omega, h (i + 1) (by simp; omega)]; simp]
    rfl

/-- A tuple is the sequence of its elements. -/
theorem seq?_tuple (l : List Val) : (tuple l).seq? = some l := by
  rw [tuple_graph, Val.seq?]
  have hlen : ∀ k, (graphFrom k l).length = l.length := by
    induction l with
    | nil => intro; rfl
    | cons v l ih => intro k; simp [graphFrom, ih]
  rw [hlen, List.range_eq_range']
  apply mapM_range'
  intro i hi
  have hp : ∀ (j : Nat) (v : Val), (match (Val.int (j + 1 : Nat), v) with
      | (k, _) => match k with | .int m => m == (i : Int) + 1 | _ => false) = (j == i) := by
    intro j v
    by_cases h : j = i
    · simp [h]
    · have : ¬(((j + 1 : Nat) : Int) = (i : Int) + 1) := by omega
      show (((j + 1 : Nat) : Int) == (i : Int) + 1) = (j == i)
      rw [beq_false_of_ne this, beq_false_of_ne h]
  rw [Nat.zero_add, find_graph i _ hp]
  have hin : 0 ≤ i ∧ i < 0 + l.length := ⟨Nat.zero_le _, by omega⟩
  simp [hin, hi]

/-! ## The module's operators

Each as Sequences.tla defines it, of the evaluator one level deeper than
application needs (`tie O w (n + 2)`), whatever the oracle `O`. -/

/-- `Len(s)`: the `n` with `DOMAIN s = 1..n`. -/
theorem len_tuple (l : List Val) : (tie O w (n + 2)).strict1 "Len" (tuple l) = .ok (.int l.length) := by
  have h := seq?_tuple l
  simp only [tuple] at h
  push_cast at h
  simp [Ctx.strict1, tuple, Ctx.seqArg, h]
  rfl

theorem seqArg_tuple (l : List Val) : Ctx.seqArg (tuple l) = .ok l := by
  unfold Ctx.seqArg; rw [seq?_tuple]; rfl

/-- `Head(s) == s[1]`. -/
theorem head_tuple (l : List Val) :
    (tie O w (n + 2)).strict1 "Head" (tuple l) = (tie O w (n + 2)).app (tuple l) (.int 1) := by
  simp [Ctx.strict1, tuple]

/-- `Tail(s) == [i \in 1..(Len(s) - 1) |-> s[i + 1]]`, of a sequence not empty. -/
theorem tail_tuple (v : Val) (l : List Val) :
    (tie O w (n + 2)).strict1 "Tail" (tuple (v :: l)) = .ok (tuple l) ∧
    ∀ i : Int, (tie O w (n + 2)).app (tuple l) (.int i) =
      if 1 ≤ i ∧ i ≤ (v :: l).length - 1 then (tie O w (n + 2)).app (tuple (v :: l)) (.int (i + 1))
      else undef "a function applied outside its domain" := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [Ctx.strict1, seqArg_tuple]; rfl
  · rw [app_tuple, app_tuple]
    simp only [List.length_cons]
    push_cast
    split <;> split
    · split
      · simp only [Int.add_sub_cancel]
        rw [List.getElem_cons (by simp; omega), dite_eq_right (by omega)]
        congr 2
        omega
      · exfalso; omega
    · exfalso; omega
    · split
      · exfalso; omega
      · rfl
    · rfl

/-- `Append(s, e) == [i \in 1..(Len(s) + 1) |-> IF i <= Len(s) THEN s[i] ELSE e]`. -/
theorem append_tuple (l : List Val) (e : Val) :
    (tie O w (n + 2)).strict2 "Append" (tuple l) e = .ok (tuple (l ++ [e])) ∧
    ∀ i : Int, (tie O w (n + 2)).app (tuple (l ++ [e])) (.int i) =
      if i ≤ l.length then (tie O w (n + 2)).app (tuple l) (.int i)
      else if i = l.length + 1 then .ok e else undef "a function applied outside its domain" := by
  refine ⟨by simp [Ctx.strict2, seqArg_tuple]; rfl, fun i => ?_⟩
  rw [app_tuple, app_tuple]
  simp only [List.length_append, List.length_singleton]
  push_cast
  by_cases h1 : 1 ≤ i ∧ i ≤ l.length
  · rw [dite_eq_left ⟨h1.1, by omega⟩, ite_eq_left h1.2, dite_eq_left h1]
    simp only [Except.ok.injEq]
    exact List.getElem_append_left (by simp; omega)
  · by_cases h2 : i = l.length + 1
    · subst h2
      rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left rfl]
      simp
    · rw [dite_eq_right (by omega)]
      by_cases h3 : i ≤ l.length
      · rw [ite_eq_left h3, dite_eq_right h1]
      · rw [ite_eq_right h3, ite_eq_right h2]

/-- `s \o t == [i \in 1..(Len(s) + Len(t)) |-> IF i <= Len(s) THEN s[i] ELSE t[i - Len(s)]]`. -/
theorem concat_tuple (l1 l2 : List Val) :
    (tie O w (n + 2)).strict2 "\\o" (tuple l1) (tuple l2) = .ok (tuple (l1 ++ l2)) ∧
    ∀ i : Int, (tie O w (n + 2)).app (tuple (l1 ++ l2)) (.int i) =
      if i ≤ l1.length then (tie O w (n + 2)).app (tuple l1) (.int i)
      else (tie O w (n + 2)).app (tuple l2) (.int (i - l1.length)) := by
  refine ⟨?_, fun i => ?_⟩
  · have h1 := seqArg_tuple l1
    have h2 := seqArg_tuple l2
    simp only [tuple] at h1 h2
    push_cast at h1 h2
    simp [Ctx.strict2, tuple, h1, h2]; rfl
  · rw [app_tuple, app_tuple, app_tuple]
    simp only [List.length_append]
    push_cast
    by_cases h1 : 1 ≤ i ∧ i ≤ l1.length
    · rw [dite_eq_left ⟨h1.1, by omega⟩, ite_eq_left h1.2, dite_eq_left h1]
      simp only [Except.ok.injEq]
      exact List.getElem_append_left (by simp; omega)
    · by_cases h3 : i ≤ l1.length
      · rw [ite_eq_left h3, dite_eq_right h1, dite_eq_right (by omega)]
      · rw [ite_eq_right h3]
        by_cases h2 : 1 ≤ i - l1.length ∧ i - l1.length ≤ l2.length
        · rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_left h2]
          simp only [Except.ok.injEq]
          rw [List.getElem_append_right (by simp; omega)]
          congr 1
          omega
        · rw [dite_eq_right (by omega), dite_eq_right h2]

/-- `a..b`, as the evaluator gives it. -/
theorem range_int (c : Ctx) (a b : Int) : c.strict2 ".." (.int a) (.int b) =
    if b - a ≥ limit then unknown "a range too large to enumerate"
    else pure (.set ((List.range (b - a + 1).toNat).map fun (i : Nat) => .int (a + i))) := rfl

/-- `DOMAIN s = 1..Len(s)`, for a sequence shorter than a range may be. -/
theorem domain_tuple (l : List Val) (h : l.length ≤ limit) :
    (tie O w (n + 2)).strict1 "DOMAIN" (tuple l) = (tie O w (n + 2)).strict2 ".." (.int 1) (.int l.length) := by
  rw [range_int, ite_eq_right (by omega)]
  simp only [Ctx.strict1, Ctx.domain, tuple]
  rw [List.map_fst_zip (by simp), show (↑l.length - 1 + 1 : Int).toNat = l.length by omega]
  congr 3
  funext i; push_cast; rw [Int.add_comm]

theorem mapM_ok {f : Nat → M Val} {g : Nat → Val} :
    ∀ k, (∀ i < k, f i = .ok (g i)) → (List.range k).mapM f = .ok ((List.range k).map g)
  | 0, _ => rfl
  | k + 1, h => by
    rw [List.range_succ, List.mapM_append, mapM_ok k fun i hi => h i (by omega), List.map_append]
    simp [h k (by omega)]; rfl

/-- `SubSeq`, as the evaluator gives it. -/
theorem subseq_int (c : Ctx) (s : Val) (m p : Int) : c.strict "SubSeq" [s, .int m, .int p] =
    tuple <$> (List.range (1 + p - m).toNat).mapM (fun (i : Nat) => part (c.app s (.int (i + m)))) := by
  show tuple <$> mapRange _ 0 _ = _
  rw [mapRange_eq, List.range_eq_range']

/-- `SubSeq(s, m, n) == [i \in 1..(1 + n - m) |-> s[i + m - 1]]`, for `m` and `n` in `s`'s
domain, or `m` past `n`. -/
theorem subseq_tuple (l : List Val) (m p : Int) (h : p < m ∨ 1 ≤ m ∧ p ≤ l.length) :
    ∃ L, (tie O w (n + 2)).strict "SubSeq" [tuple l, .int m, .int p] = .ok (tuple L) ∧
    ∀ i : Int, (tie O w (n + 2)).app (tuple L) (.int i) =
      if 1 ≤ i ∧ i ≤ 1 + p - m then (tie O w (n + 2)).app (tuple l) (.int (i + m - 1))
      else undef "a function applied outside its domain" := by
  have hk : ∀ i < (1 + p - m).toNat, (i : Int) + m - 1 < l.length ∧ 0 ≤ (i : Int) + m - 1 := by
    intro i hi; omega
  let g : Nat → Val := fun i => if hi : i < (1 + p - m).toNat then
    l[((i : Int) + m - 1).toNat]'(by have := hk i hi; omega) else .bool false
  refine ⟨(List.range (1 + p - m).toNat).map g, ?_, ?_⟩
  · rw [subseq_int]
    rw [mapM_ok (g := g) _ fun i hi => by
      rw [app_tuple, dite_eq_left (by have := hk i hi; omega)]
      simp only [g, dite_eq_left hi, soft]]
    rfl
  · intro i
    rw [app_tuple, app_tuple]
    simp only [List.length_map, List.length_range]
    by_cases hi : 1 ≤ i ∧ i ≤ 1 + p - m
    · rw [dite_eq_left ⟨hi.1, by omega⟩, ite_eq_left hi, dite_eq_left ⟨by omega, by omega⟩]
      simp only [List.getElem_map, List.getElem_range, Except.ok.injEq, g]
      rw [dite_eq_left (by omega)]
      congr 1; omega
    · rw [dite_eq_right (by omega), ite_eq_right hi]

end Manyanlib.Ref
