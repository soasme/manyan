import Manyanlib.Ref.Canon
import Manyanlib.Ref.Fragment
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# The evaluator `ref` runs

`tieFast` is `tie` (`Manyanlib/Ref/Sem.lean`), but it evaluates a side of `/\`,
`\/`, `=>` or `<<A>>_v`, or a member of a quantifier's or `ENABLED`'s
set, only where the ones before it do not decide the answer, and the `A`
of `[A]_v` only where `UNCHANGED v` is not `TRUE`; it sorts only a value
not in order, comparing two values in place, there and in sorting
(`canonV`, which `canon_fast` makes what `Val.canon` runs); and it looks a name up
once, the world's definitions in a table built once, and a built-in
operator in a set; and it reads `v \in S`, `S` an enumerated set of
Booleans, numbers, strings or model values of `v`'s kind, with `==` up
to the first element equal to `v`. Eight or more values of one shape
(`Sh`) in order it compares with `Val.cmp` (`equal_shape`), reading
`v \in S` (`memberS`) and making a set (`distinctF`), a list that
sorting keeps whole kept as listed. `tie_fast` proves the two equal, and as `@[csimp]` makes the compiled `ref` run
`tieFast` wherever `tie` is called after this module: every proof is
about `tie`, and stays true of what runs.
-/

namespace Manyanlib.Ref

/-- `anyOf (l.map (· ()))`, running each member only where the ones before
it do not make it `TRUE`. -/
def anyOfL : List (Unit → M Bool) → M Bool
  | [] => pure false
  | t :: rest => match t () with
    | .ok true => pure true
    | .ok false => anyOfL rest
    | .error e => match anyOfL rest with
      | .ok true => pure true
      | .error (.unknown why) => .error (.unknown why)
      | _ => .error e

theorem anyOfL_map {α} (f : α → M Bool) (l : List α) :
    anyOfL (l.map fun a _ => f a) = anyOf (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map, anyOfL, ih]
    rcases f a with e | _ | _ <;> rfl

/-- `connective o x (y ())`, running `y` only where `x` does not decide it. -/
def connectiveL (o : String) (x : M Bool) (y : Unit → M Bool) : M Bool :=
  if o == "/\\" then match x with
    | .ok false => .ok false
    | _ => connective o x (y ())
  else if o == "\\/" then match x with
    | .ok true => .ok true
    | _ => connective o x (y ())
  else match x with
    | .ok false => .ok true
    | _ => connective o x (y ())

theorem connectiveL_eq (o : String) (x y : M Bool) : connectiveL o x (fun _ => y) = connective o x y := by
  unfold connectiveL connective
  cases (o == "/\\") <;> cases (o == "\\/") <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rcases x with e | _ | _ <;> rfl

/-! ## Values already in order -/

/-- `Before x y`, decided. -/
def before (x y : List Int) : Bool := decide (x ≤ y) && (x != y || x == [6])

theorem before_iff {x y : List Int} : before x y = true ↔ Before x y := by
  unfold before Before
  by_cases h : x = y <;> simp [h]

theorem before_trans {x y z : List Int} (h1 : Before x y) (h2 : Before y z) : Before x z := by
  refine ⟨List.le_trans h1.1 h2.1, fun e => h1.2 ?_⟩
  subst e
  exact List.le_antisymm h1.1 h2.1

/-! ## Codes compared without building them -/

/-- The order of `Val.enc`'s first code, the kind of a value. -/
def Val.kind : Val → Int
  | .bool _ => 0 | .int _ => 1 | .str _ => 2 | .model _ => 3 | .set _ => 4 | .fcn _ => 5 | .lazy _ => 6

/-- The order of two strings' character codes, each followed by -1. -/
def cmpChars : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c :: x, d :: y => match compare (c.toNat : Int) d.toNat with
    | .eq => cmpChars x y
    | o => o

/-- `cmpChars` of two strings' characters, by the runtime's comparison
of the strings, without listing them. -/
def cmpStr (x y : String) : Ordering := if x == y then .eq else if x < y then .lt else .gt

theorem cmpChars_eq : ∀ x y : List Char, cmpChars x y = if x = y then .eq else if x < y then .lt else .gt
  | [], [] => rfl
  | [], d :: y => by simp [cmpChars, List.nil_lt_cons]
  | c :: x, [] => by simp [cmpChars, List.not_lt_nil]
  | c :: x, d :: y => by
    have ih := cmpChars_eq x y
    have hlt : c < d ↔ (c.toNat : Int) < d.toNat := by
      rw [Char.lt_def, UInt32.lt_iff_toNat_lt]
      show _ < _ ↔ ((c.val.toNat : Nat) : Int) < ((d.val.toNat : Nat) : Int); omega
    have heq : c = d ↔ (c.toNat : Int) = d.toNat := by rw [← Char.toNat_inj]; omega
    simp only [cmpChars, compare, compareOfLessAndEq, List.cons.injEq, List.cons_lt_cons_iff]
    by_cases h : (c.toNat : Int) < d.toNat
    · have : c ≠ d := fun e => by subst e; omega
      simp [h, hlt.2 h, this]
    · by_cases e : (c.toNat : Int) = d.toNat
      · have e' := heq.2 e; subst e'
        simp [ih]
      · have h1 : ¬ c < d := fun x => h (hlt.1 x)
        have h2 : ¬ c = d := fun x => e (heq.1 x)
        simp [h, e, h1, h2]

theorem cmpStr_eq (x y : String) : cmpStr x y = cmpChars x.toList y.toList := by
  rw [cmpChars_eq]
  simp only [cmpStr, beq_iff_eq, ← String.toList_inj]
  rfl

mutual
/-- The order of `Val.enc` of two values with nothing kept unevaluated,
without building it. -/
def Val.cmp : Val → Val → Ordering
  | .bool x, .bool y => compare (if x then (1 : Int) else 0) (if y then 1 else 0)
  | .int x, .int y => compare x y
  | .str x, .str y => cmpStr x y
  | .model x, .model y => cmpStr x y
  | .set l, .set m => cmpSets l m
  | .fcn g, .fcn h => cmpFcns g h
  | a, b => compare a.kind b.kind
termination_by a b => sizeOf a + sizeOf b
def cmpSets : List Val → List Val → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: l, b :: m => match Val.cmp a b with
    | .eq => cmpSets l m
    | o => o
termination_by l m => sizeOf l + sizeOf m
def cmpFcns : List (Val × Val) → List (Val × Val) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (a, x) :: g, (b, y) :: h => match Val.cmp a b with
    | .eq => match Val.cmp x y with
      | .eq => cmpFcns g h
      | o => o
    | o => o
termination_by g h => sizeOf g + sizeOf h
end

/-- What an `Ordering` of two codes says, whatever follows each. -/
def Ord3 (o : Ordering) (x y : List Int) : Prop :=
  match o with
  | .lt => ∀ r s, x ++ r < y ++ s
  | .eq => x = y
  | .gt => ∀ r s, y ++ s < x ++ r

theorem ord3_int {x y : Int} : Ord3 (compare x y) [x] [y] := by
  by_cases h : x < y
  · simp only [compare, compareOfLessAndEq, h, ite_true, Ord3]; intro r s; exact List.cons_lt_cons_iff.2 (.inl h)
  · by_cases e : x = y
    · subst e; simp [compare, compareOfLessAndEq, Ord3]
    · simp only [compare, compareOfLessAndEq, h, e, ite_false, Ord3]; intro r s; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_cons {t : Int} {o : Ordering} {x y : List Int} (h : Ord3 o x y) : Ord3 o (t :: x) (t :: y) := by
  cases o <;> simp only [Ord3] at h ⊢
  · intro r s; exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, h r s⟩)
  · rw [h]
  · intro r s; exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, h r s⟩)

theorem ord3_append {o : Ordering} {x y : List Int} (t : List Int) (h : Ord3 o x y) : Ord3 o (t ++ x) (t ++ y) := by
  induction t with
  | nil => simpa using h
  | cons a t ih => simpa using ord3_cons (t := a) ih

/-- Each code is one `Ord3` relates. -/
def chars (x : List Char) : List Int := x.map fun ch => (ch.toNat : Int)

theorem ord3_chars : ∀ x y : List Char, ∃ o, cmpChars x y = o ∧
    Ord3 o (chars x ++ [-1]) (chars y ++ [-1])
  | [], [] => ⟨.eq, rfl, rfl⟩
  | [], d :: y => ⟨.lt, rfl, fun r s => by
      simp only [chars, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
      exact List.cons_lt_cons_iff.2 (.inl (by omega))⟩
  | c :: x, [] => ⟨.gt, rfl, fun r s => by
      simp only [chars, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
      exact List.cons_lt_cons_iff.2 (.inl (by omega))⟩
  | c :: x, d :: y => by
    obtain ⟨o, ho, hr⟩ := ord3_chars x y
    by_cases h : (c.toNat : Int) < d.toNat
    · refine ⟨.lt, by simp [cmpChars, compare, compareOfLessAndEq, h], fun r s => ?_⟩
      simp only [chars, List.map_cons, List.cons_append]; exact List.cons_lt_cons_iff.2 (.inl h)
    · by_cases e : (c.toNat : Int) = d.toNat
      · have e' : c = d := Char.toNat_inj.mp (by omega)
        subst e'
        refine ⟨o, by simp [cmpChars, compare, compareOfLessAndEq, ho], ?_⟩
        simpa [chars] using ord3_cons (t := (c.toNat : Int)) hr
      · refine ⟨.gt, by simp [cmpChars, compare, compareOfLessAndEq, h, e], fun r s => ?_⟩
        simp only [chars, List.map_cons, List.cons_append]; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_seq {o o' : Ordering} {x y r' s' : List Int} (h : Ord3 o x y) (h' : Ord3 o' r' s') :
    Ord3 (o.then o') (x ++ r') (y ++ s') := by
  cases o <;> simp only [Ord3] at h ⊢
  · intro r s; simpa only [List.append_assoc] using h (r' ++ r) (s' ++ s)
  · subst h; exact ord3_append x h'
  · intro r s; simpa only [List.append_assoc] using h (r' ++ r) (s' ++ s)

theorem enc_kind : ∀ v : Val, ∃ r, v.enc = v.kind :: r := by
  intro v; cases v <;> rw [Val.enc] <;> exact ⟨_, rfl⟩

theorem ord3_kind {a b : Val} (h : a.kind ≠ b.kind) : Ord3 (compare a.kind b.kind) a.enc b.enc := by
  obtain ⟨ra, ea⟩ := enc_kind a
  obtain ⟨rb, eb⟩ := enc_kind b
  rw [ea, eb]
  by_cases hl : a.kind < b.kind
  · simp only [compare, compareOfLessAndEq, hl, ite_true, Ord3]; intro r s; exact List.cons_lt_cons_iff.2 (.inl hl)
  · simp only [compare, compareOfLessAndEq, hl, h, ite_false, Ord3]; intro r s; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_nil {b : Val} {x : List Int} (hb : b.ground) : Ord3 .lt [-1] (b.enc ++ x) := by
  obtain ⟨t, u, e, ht, -⟩ := enc_cons b hb
  rw [e]; intro r s; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_nil' {a : Val} {x : List Int} (ha : a.ground) : Ord3 .gt (a.enc ++ x) [-1] := by
  obtain ⟨t, u, e, ht, -⟩ := enc_cons a ha
  rw [e]; intro r s; exact List.cons_lt_cons_iff.2 (.inl (by omega))

theorem ord3_cmp_n : ∀ n,
    (∀ a b : Val, sizeOf a + sizeOf b < n → a.ground → b.ground → Ord3 (a.cmp b) a.enc b.enc) ∧
    (∀ l m : List Val, sizeOf l + sizeOf m < n → (∀ a ∈ l, a.ground) → (∀ b ∈ m, b.ground) →
      Ord3 (cmpSets l m) ((l.map Val.enc).flatten ++ [-1]) ((m.map Val.enc).flatten ++ [-1])) ∧
    (∀ g h : List (Val × Val), sizeOf g + sizeOf h < n → (∀ p ∈ g, p.1.ground ∧ p.2.ground) →
      (∀ p ∈ h, p.1.ground ∧ p.2.ground) →
      Ord3 (cmpFcns g h) ((g.map fun p => p.1.enc ++ p.2.enc).flatten ++ [-1])
        ((h.map fun p => p.1.enc ++ p.2.enc).flatten ++ [-1]))
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨iv, il, ifn⟩ := ord3_cmp_n n
    refine ⟨fun a b hn ga gb => ?_, fun l m hn gl gm => ?_, fun g h hn gg gh => ?_⟩
    · cases a <;> cases b
      all_goals try (simp [Val.ground] at ga; done)
      all_goals try (simp [Val.ground] at gb; done)
      all_goals try (simp only [Val.cmp]; exact ord3_kind (by simp [Val.kind]))
      · rename_i x y; simp only [Val.cmp]; rw [Val.enc, Val.enc]; exact ord3_cons ord3_int
      · rename_i x y; simp only [Val.cmp]; rw [Val.enc, Val.enc]; exact ord3_cons ord3_int
      · rename_i x y; simp only [Val.cmp]; rw [Val.enc, Val.enc, cmpStr_eq]
        obtain ⟨o, ho, h⟩ := ord3_chars x.toList y.toList
        rw [ho]; simpa [chars] using ord3_cons (t := 2) h
      · rename_i x y; simp only [Val.cmp]; rw [Val.enc, Val.enc, cmpStr_eq]
        obtain ⟨o, ho, h⟩ := ord3_chars x.toList y.toList
        rw [ho]; simpa [chars] using ord3_cons (t := 3) h
      · rename_i x y; simp only [Val.cmp]; rw [enc_set, enc_set]
        exact ord3_cons (il x y (by simp at hn; omega) ((ground_set x).1 ga) ((ground_set y).1 gb))
      · rename_i x y; simp only [Val.cmp]; rw [enc_fcn, enc_fcn]
        exact ord3_cons (ifn x y (by simp at hn; omega) ((ground_fcn x).1 ga) ((ground_fcn y).1 gb))
    · cases l <;> cases m
      · rw [cmpSets]; rfl
      · rename_i b m; rw [cmpSets]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc, List.map_nil, List.flatten_nil, List.nil_append]
          using ord3_nil (x := (m.map Val.enc).flatten ++ [-1]) (gm b (.head _))
      · rename_i a l; rw [cmpSets]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc, List.map_nil, List.flatten_nil, List.nil_append]
          using ord3_nil' (x := (l.map Val.enc).flatten ++ [-1]) (gl a (.head _))
      · rename_i a l b m
        simp only [List.cons.sizeOf_spec] at hn
        have h := ord3_seq (iv a b (by omega) (gl a (.head _)) (gm b (.head _)))
          (il l m (by omega) (fun a h => gl a (.tail _ h)) (fun b h => gm b (.tail _ h)))
        have e : cmpSets (a :: l) (b :: m) = (a.cmp b).then (cmpSets l m) := by
          rw [cmpSets]; cases a.cmp b <;> rfl
        rw [e]; simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using h
    · cases g <;> cases h
      · rw [cmpFcns]; rfl
      · rename_i q h; rw [cmpFcns]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc, List.map_nil, List.flatten_nil, List.nil_append]
          using ord3_nil (x := q.2.enc ++ ((h.map fun p => p.1.enc ++ p.2.enc).flatten ++ [-1])) (gh q (.head _)).1
      · rename_i p g; rw [cmpFcns]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc, List.map_nil, List.flatten_nil, List.nil_append]
          using ord3_nil' (x := p.2.enc ++ ((g.map fun p => p.1.enc ++ p.2.enc).flatten ++ [-1])) (gg p (.head _)).1
      · rename_i p g q h
        obtain ⟨a, x⟩ := p
        obtain ⟨b, y⟩ := q
        simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hn
        have hh := ord3_seq (iv a b (by omega) (gg _ (.head _)).1 (gh _ (.head _)).1)
          (ord3_seq (iv x y (by omega) (gg _ (.head _)).2 (gh _ (.head _)).2)
            (ifn g h (by omega) (fun p h => gg p (.tail _ h)) (fun p h => gh p (.tail _ h))))
        have e : cmpFcns ((a, x) :: g) ((b, y) :: h) = (a.cmp b).then ((x.cmp y).then (cmpFcns g h)) := by
          rw [cmpFcns]; cases a.cmp b <;> cases x.cmp y <;> rfl
        rw [e]; simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using hh

theorem ord3_cmp {a b : Val} (ga : a.ground) (gb : b.ground) : Ord3 (a.cmp b) a.enc b.enc :=
  (ord3_cmp_n _).1 a b (Nat.lt_succ_self _) ga gb

/-- `a.enc == b.enc`, of values with nothing kept unevaluated by `cmp`,
without building either code. -/
def encEq (a b : Val) : Bool :=
  if a.ground && b.ground then a.cmp b == .eq else a.enc == b.enc

theorem encEq_eq (a b : Val) : encEq a b = (a.enc == b.enc) := by
  unfold encEq
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    have := ord3_cmp h.1 h.2
    cases e : a.cmp b <;> rw [e] at this <;> simp only [Ord3] at this
    · have := this [] []; simp only [List.append_nil] at this
      have ne : a.enc ≠ b.enc := fun e => List.lt_irrefl _ (e ▸ this)
      simp [ne]
    · simp [this]
    · have := this [] []; simp only [List.append_nil] at this
      have ne : a.enc ≠ b.enc := fun e => List.lt_irrefl _ (e ▸ this)
      simp [ne]
  · rfl

/-- `xs.map (·.2.enc) == ys.map (·.2.enc)`, through `encEq`. -/
def keysEq {α} : List (α × Val) → List (α × Val) → Bool
  | [], [] => true
  | (_, a) :: xs, (_, b) :: ys => encEq a b && keysEq xs ys
  | _, _ => false

theorem keysEq_eq {α} : ∀ (xs ys : List (α × Val)), keysEq xs ys = (xs.map (·.2.enc) == ys.map (·.2.enc))
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl
  | (_, a) :: xs, (_, b) :: ys => by
    simp only [keysEq, encEq_eq, keysEq_eq xs ys, List.map_cons, List.cons_beq_cons]

/-- `before a.code b.code`, without building either code. -/
def beforeV (a b : Val) : Bool :=
  if a.ground then (if b.ground then a.cmp b == .lt else true) else !b.ground

theorem beforeV_eq (a b : Val) : beforeV a b = before a.code b.code := by
  have ne : ∀ {x y : List Int}, x < y → x ≠ y := fun h e => List.lt_irrefl _ (e ▸ h)
  unfold beforeV before
  by_cases ga : a.ground <;> by_cases gb : b.ground
  · have h := ord3_cmp ga gb
    have six := code_lt_six ga
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    cases e : a.cmp b <;> rw [e] at h <;> simp only [Ord3] at h
    · have h := h [] []; simp only [List.append_nil] at h
      simp [List.le_of_lt h, ne h]
    · rw [h] at six ⊢; simp [ne six]
    · have h := h [] []; simp only [List.append_nil] at h
      simp [List.not_le.2 h]
  · have six := code_lt_six ga
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    simp [List.le_of_lt six, ne six]
  · have six := code_lt_six gb
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    simp [List.not_le.2 six]
  · simp [Val.code, ga, gb]

/-- Each member of `l` in relation `r` to the next. -/
def inChain {α} (r : α → α → Bool) : List α → Bool
  | a :: b :: l => r a b && inChain r (b :: l)
  | _ => true

theorem inChain_pairwise {α} {R : α → α → Prop} {r : α → α → Bool} (hr : ∀ a b, r a b = true → R a b)
    (ht : ∀ a b c, R a b → R b c → R a c) : ∀ {l : List α}, inChain r l = true → l.Pairwise R
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [inChain, Bool.and_eq_true] at h
    have hl := inChain_pairwise hr ht h.2
    refine .cons (fun c hc => ?_) hl
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hr _ _ h.1
    · exact ht _ _ _ (hr _ _ h.1) (List.rel_of_pairwise_cons hl hc)

/-- `Canon v`, decided: the order is checked before the members are. -/
def Val.inOrder : Val → Bool
  | .set l => inChain beforeV l && l.attach.all fun ⟨a, _⟩ => a.inOrder
  | .fcn g => inChain (fun p q => beforeV p.1 q.1) g &&
      g.attach.all fun ⟨p, _⟩ => p.1.inOrder && p.2.inOrder
  | _ => true
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ g›; cases p; simp at *; omega)

theorem inOrder_canon : ∀ v : Val, v.inOrder = true → Canon v
  | .bool _, _ => .bool _
  | .int _, _ => .int _
  | .str _, _ => .str _
  | .model _, _ => .model _
  | .lazy _, _ => .lazy _
  | .set l, h => by
    rw [Val.inOrder] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine .set (fun a ha => ?_) (inChain_pairwise (α := Val) (R := fun a b => Before a.code b.code) (fun _ _ e => before_iff.1 (beforeV_eq _ _ ▸ e)) (fun _ _ _ h1 h2 => before_trans h1 h2) h.1)
    have := List.sizeOf_lt_of_mem ha
    exact inOrder_canon a (h.2 ⟨a, ha⟩ (List.mem_attach _ _))
  | .fcn g, h => by
    rw [Val.inOrder] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine .fcn (fun p hp => ?_) (fun p hp => ?_)
      (inChain_pairwise (α := Val × Val) (R := fun p q => Before p.1.code q.1.code) (fun _ _ e => before_iff.1 (beforeV_eq _ _ ▸ e)) (fun _ _ _ h1 h2 => before_trans h1 h2) h.1)
    · have := List.sizeOf_lt_of_mem hp
      exact inOrder_canon p.1 (h.2 ⟨p, hp⟩ (List.mem_attach _ _)).1
    · have := List.sizeOf_lt_of_mem hp
      exact inOrder_canon p.2 (h.2 ⟨p, hp⟩ (List.mem_attach _ _)).2
termination_by v => sizeOf v
decreasing_by all_goals (simp_wf; first | omega | (cases p; simp at *; omega))

/-! ## Sorting without codes -/

/-- `decide (a.code ≤ b.code)`, without building either code. -/
def leV (a b : Val) : Bool :=
  if a.ground then (if b.ground then a.cmp b != .gt else true) else !b.ground

theorem leV_eq (a b : Val) : leV a b = decide (a.code ≤ b.code) := by
  unfold leV
  by_cases ga : a.ground <;> by_cases gb : b.ground
  · have h := ord3_cmp ga gb
    simp only [Val.code, ga, gb, ite_true]
    cases e : a.cmp b <;> rw [e] at h <;> simp only [Ord3] at h
    · have h := h [] []; simp only [List.append_nil] at h; simp [List.le_of_lt h]
    · simp [h]
    · have h := h [] []; simp only [List.append_nil] at h; simp [List.not_le.2 h]
  · have six := code_lt_six ga
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    simp [List.le_of_lt six]
  · have six := code_lt_six gb
    simp only [Val.code, ga, gb, ite_true] at six ⊢
    simp [List.not_le.2 six]
  · simp [Val.code, ga, gb]

/-- `q.code == p.code && p.code != [6]`, without building either code. -/
def sameV (q p : Val) : Bool := q.ground && p.ground && q.cmp p == .eq

theorem sameV_eq (q p : Val) : sameV q p = (q.code == p.code && p.code != [6]) := by
  have ne : ∀ {x y : List Int}, x < y → x ≠ y := fun h e => List.lt_irrefl _ (e ▸ h)
  unfold sameV
  by_cases gq : q.ground <;> by_cases gp : p.ground
  · have h := ord3_cmp gq gp
    have six := code_lt_six gp
    simp only [Val.code, gq, gp, ite_true] at six ⊢
    cases e : q.cmp p <;> rw [e] at h <;> simp only [Ord3] at h
    · have h := h [] []; simp only [List.append_nil] at h; simp [ne h]
    · simp [h, ne six]
    · have h := h [] []; simp only [List.append_nil] at h; simp [Ne.symm (ne h)]
  · simp [Val.code, gq, gp]
  · have six := code_lt_six gp
    simp only [Val.code, gq, gp, ite_true] at six ⊢
    simp [Ne.symm (ne six)]
  · simp [Val.code, gq, gp]

/-- `sortBy.nub` of the keys `(key ·).code`, comparing keys in place. -/
def nubV {α} (key : α → Val) : List α → List α
  | [] => []
  | p :: l => p :: nubV key (l.dropWhile fun q => sameV (key q) (key p))
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

theorem nubV_eq {α} (key : α → Val) : ∀ (l : List α),
    (sortBy.nub (l.map fun a => ((key a).code, a))).map Prod.snd = nubV key l
  | [] => by simp [sortBy.nub, nubV]
  | p :: l => by
    rw [List.map_cons, sortBy.nub, nubV, List.dropWhile_map]
    have e : ((fun q : List Int × α => q.1 == ((key p).code, p).1 && ((key p).code, p).1 != [6]) ∘
        fun a => ((key a).code, a)) = fun q => sameV (key q) (key p) := by
      funext q; simp [sameV_eq]
    rw [e, List.map_cons, nubV_eq key (l.dropWhile _)]
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

/-- `leV` of keys whose `ground` is kept beside each. -/
def leG {α} (key : α → Val) (p q : Bool × α) : Bool :=
  if p.1 then (if q.1 then (key p.2).cmp (key q.2) != .gt else true) else !q.1

/-- `nubV` of keys whose `ground` is kept beside each. -/
def nubG {α} (key : α → Val) : List (Bool × α) → List (Bool × α)
  | [] => []
  | p :: l => p :: nubG key (l.dropWhile fun q => q.1 && p.1 && (key q.2).cmp (key p.2) == .eq)
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

theorem nubG_eq {α} (key : α → Val) : ∀ (l : List α),
    nubG key (l.map fun a => ((key a).ground, a)) = (nubV key l).map fun a => ((key a).ground, a)
  | [] => by simp [nubG, nubV]
  | p :: l => by
    rw [List.map_cons, nubG, nubV, List.dropWhile_map, List.map_cons]
    have e : ((fun q : Bool × α => q.1 && ((key p).ground, p).1 && (key q.2).cmp (key ((key p).ground, p).2) == .eq) ∘
        fun a => ((key a).ground, a)) = fun q => sameV (key q) (key p) := by
      funext q; simp [sameV]
    rw [e, nubG_eq key (l.dropWhile _)]
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

/-- `sortBy (key ·).code`, comparing keys in place, each key's `ground`
found once. -/
def sortV {α} (key : α → Val) (l : List α) : List α :=
  (nubG key ((l.map fun a => ((key a).ground, a)).mergeSort (leG key))).map Prod.snd

theorem sortV_eq {α} (key : α → Val) (l : List α) : sortV key l = sortBy (fun a => (key a).code) l := by
  unfold sortV sortBy
  rw [← List.map_mergeSort (r := fun a b => leV (key a) (key b)) (fun a _ b _ => by simp [leG, leV]),
    ← List.map_mergeSort (r := fun a b => leV (key a) (key b)) (fun a _ b _ => leV_eq _ _), nubG_eq, nubV_eq,
    List.map_map]
  exact List.map_id'' (fun _ => rfl) _

/-- `Val.canon`, sorting by `leV`. -/
def canonV : Val → Val
  | .set l => .set (sortV id (l.attach.map fun ⟨a, _⟩ => canonV a))
  | .fcn g => .fcn (sortV (·.1) (g.attach.map fun ⟨p, _⟩ => (canonV p.1, canonV p.2)))
  | v => v
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ g›; cases p; simp at *; omega)

theorem canonV_eq : ∀ v : Val, canonV v = v.canon
  | .set l => by
    rw [canonV, canon_set, sortV_eq]
    congr 2
    apply List.map_congr_left
    rintro ⟨a, ha⟩ -
    have := List.sizeOf_lt_of_mem ha
    exact canonV_eq a
  | .fcn g => by
    rw [canonV, canon_fcn, sortV_eq]
    congr 2
    apply List.map_congr_left
    rintro ⟨p, hp⟩ -
    have := List.sizeOf_lt_of_mem hp
    have h1 : sizeOf p.1 < sizeOf p := by cases p; simp; omega
    have h2 : sizeOf p.2 < sizeOf p := by cases p; simp; omega
    show (canonV p.1, canonV p.2) = (p.1.canon, p.2.canon)
    rw [canonV_eq p.1, canonV_eq p.2]
  | .bool _ | .int _ | .str _ | .model _ | .lazy _ => by unfold canonV Val.canon; rfl
termination_by v => sizeOf v

/-- The compiled `ref` sorts by `leV`, without building codes. -/
@[csimp] theorem canon_fast : @Val.canon = @canonV := by
  funext v; exact (canonV_eq v).symm

/-- `Val.canon`, which leaves a value already in order as it is. -/
def canonFast (v : Val) : Val := if v.inOrder then v else canonV v

theorem canonFast_eq : canonFast = Val.canon := by
  funext v
  unfold canonFast
  split
  · next h => exact (canon_idem v (inOrder_canon v h)).symm
  · exact canonV_eq v

/-! ## Values of one shape, compared in place -/

/-- What `=` compares of a value: each atom's kind, a set's elements',
a function's keys' and its values' by key; `empty` of no value, as an
empty set's elements. Two values that fit one shape are compared kind
with kind. A function's values have a row of shapes: `all v`, each of
shape `v`; `key c v r`, the value at the key of code `c` of shape `v`,
the others as `r` has them. -/
inductive Sh where
  | empty
  | atom (k : Int)
  | set (e : Sh)
  | fcn (k r : Sh)
  | all (v : Sh)
  | key (c : List Int) (v r : Sh)

/-- The shape a row gives the value at the key of code `d`. -/
def Sh.at : Sh → List Int → Sh
  | .all v, _ => v
  | .key c v r, d => if c = d then v else r.at d
  | s, _ => s

/-- A row without its keys of code `d`. -/
def Sh.erase : Sh → List Int → Sh
  | .key c v r, d => if c = d then r.erase d else .key c v (r.erase d)
  | s, _ => s

theorem Sh.at_size : ∀ (r : Sh) (d : List Int), sizeOf (r.at d) ≤ sizeOf r
  | .key c v r, d => by
    unfold Sh.at; split
    · simp only [Sh.key.sizeOf_spec]; omega
    · have := Sh.at_size r d; simp only [Sh.key.sizeOf_spec]; omega
  | .all v, _ => by simp [Sh.at]
  | .empty, _ | .atom _, _ | .set _, _ | .fcn _ _, _ => Nat.le_refl _

theorem Sh.erase_size : ∀ (r : Sh) (d : List Int), sizeOf (r.erase d) ≤ sizeOf r
  | .key c v r, d => by
    unfold Sh.erase; split
    · have := Sh.erase_size r d; simp; omega
    · have := Sh.erase_size r d; simp; omega
  | .all _, _ | .empty, _ | .atom _, _ | .set _, _ | .fcn _ _, _ => Nat.le_refl _

theorem Sh.erase_at : ∀ (r : Sh) {c d : List Int}, c ≠ d → (r.erase c).at d = r.at d
  | .key c' v r, c, d, h => by
    have ih := Sh.erase_at r h
    by_cases e : c' = c
    · subst e; simp only [Sh.erase, if_true, ih, Sh.at, if_neg h]
    · simp only [Sh.erase, if_neg e, Sh.at]; split
      · rfl
      · exact ih
  | .all _, _, _, _ | .empty, _, _, _ | .atom _, _, _, _ | .set _, _, _, _ | .fcn _ _, _, _, _ => rfl

/-- The depth `tie` needs to compare two values of shape `s`. -/
def Sh.need : Sh → Nat
  | .empty | .atom _ => 0
  | .set e => e.need + 2
  | .fcn k r => max k.need r.need + 4
  | .all v => v.need
  | .key _ v r => max v.need r.need

theorem Sh.at_need : ∀ (r : Sh) (d : List Int), (r.at d).need ≤ r.need
  | .key c v r, d => by
    unfold Sh.at; split
    · simp only [Sh.need]; omega
    · have := Sh.at_need r d; simp only [Sh.need]; omega
  | .all v, _ => Nat.le_refl _
  | .empty, _ | .atom _, _ | .set _, _ | .fcn _ _, _ => Nat.le_refl _

/-- The shape of values of shape `s` or of `t`, and the row of rows `s`
and `t`. -/
def Sh.join : Sh → Sh → Option Sh
  | .empty, t => some t
  | .atom k, .empty => some (.atom k)
  | .atom k, .atom j => if k == j then some (.atom k) else none
  | .set e, .empty => some (.set e)
  | .set e, .set f => Sh.set <$> e.join f
  | .fcn k r, .empty => some (.fcn k r)
  | .fcn k r, .fcn k' r' => do pure (.fcn (← k.join k') (← r.join r'))
  | .all v, .all w => Sh.all <$> v.join w
  | .key c v r, t@(.all _) | .key c v r, t@(.key ..) =>
    do pure (.key c (← v.join (t.at c)) (← r.join (t.erase c)))
  | .all v, .key d w r => do pure (.key d (← v.join w) (← (Sh.all v).join (r.erase d)))
  | _, _ => none
termination_by s t => sizeOf s + sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Sh.at_size t c; subst_vars; simp only [Sh.all.sizeOf_spec, Sh.key.sizeOf_spec] at *; omega)
    | (have := Sh.erase_size t c; subst_vars; simp only [Sh.all.sizeOf_spec, Sh.key.sizeOf_spec] at *; omega)
    | (have := Sh.erase_size r d; omega)

/-- `v` is of shape `s`. -/
def Shaped : Sh → Val → Prop
  | .atom k, v => v.kind = k ∧ v.kind < 4
  | .set e, .set l => ∀ u ∈ l, Shaped e u
  | .fcn k r, .fcn g => ∀ p ∈ g, Shaped k p.1 ∧ Shaped (r.at p.1.code) p.2
  | _, _ => False
termination_by s => sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Sh.at_size r p.1.code; omega)

mutual
/-- The shape of a value with nothing kept unevaluated, if it has one. -/
def Val.shape : Val → Option Sh
  | .set l => Sh.set <$> shapeL l
  | .fcn g => do pure (.fcn (← shapeK g) (← (Sh.all <$> shapeV g) <|>
      if inChain (fun p q => beforeV p.1 q.1 && p.1.ground) g then rowOf g else none))
  | .lazy _ => none
  | v => some (.atom v.kind)
termination_by v => sizeOf v
def shapeL : List Val → Option Sh
  | [] => some .empty
  | a :: l => do (← a.shape).join (← shapeL l)
termination_by l => sizeOf l
def shapeK : List (Val × Val) → Option Sh
  | [] => some .empty
  | p :: g => do (← p.1.shape).join (← shapeK g)
termination_by g => sizeOf g
decreasing_by all_goals (simp_wf; try (cases p; simp; omega))
def shapeV : List (Val × Val) → Option Sh
  | [] => some .empty
  | p :: g => do (← p.2.shape).join (← shapeV g)
termination_by g => sizeOf g
decreasing_by all_goals (simp_wf; try (cases p; simp; omega))
/-- The row of a function's values, each at its key. `Val.shape` asks it
of keys in order, of codes apart. -/
def rowOf : List (Val × Val) → Option Sh
  | [] => some (.all .empty)
  | p :: g => do pure (.key p.1.code (← p.2.shape) (← rowOf g))
termination_by g => sizeOf g
decreasing_by all_goals (simp_wf; try (cases p; simp; omega))
end

/-! ### Two values of one shape in order: `equal` is `cmp`'s -/

section
open Classical

theorem shaped_empty (a : Val) : ¬ Shaped .empty a := by simp [Shaped]
theorem shaped_all (v : Sh) (a : Val) : ¬ Shaped (.all v) a := by simp [Shaped]
theorem shaped_key (c v r) (a : Val) : ¬ Shaped (.key c v r) a := by simp [Shaped]

/-- A join fits what either side fits, and gives each key what either
side's row gives it. -/
theorem join_shaped_n : ∀ n (s t u : Sh), sizeOf s + sizeOf t < n → s.join t = some u →
    (∀ a, (Shaped s a → Shaped u a) ∧ (Shaped t a → Shaped u a)) ∧
    (∀ d a, (Shaped (s.at d) a → Shaped (u.at d) a) ∧ (Shaped (t.at d) a → Shaped (u.at d) a))
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, s, t, u, hn, h => by
    have ih := join_shaped_n n
    -- a value shape is its own row
    have val : ∀ {s u : Sh}, (∀ d, s.at d = s) → (∀ d, u.at d = u) →
        (∀ a, Shaped s a → Shaped u a) → ∀ d a, Shaped (s.at d) a → Shaped (u.at d) a :=
      fun hs hu f d a h => by rw [hu]; rw [hs] at h; exact f a h
    cases s with
    | empty =>
      simp only [Sh.join, Option.some.injEq] at h; subst h
      exact ⟨fun a => ⟨fun h => absurd h (shaped_empty a), id⟩,
        fun d a => ⟨fun h => absurd h (shaped_empty a), id⟩⟩
    | atom k =>
      cases t <;> simp only [Sh.join, Option.some.injEq, reduceCtorEq] at h
      · subst h
        exact ⟨fun a => ⟨id, fun h => absurd h (shaped_empty a)⟩,
          fun d a => ⟨id, fun h => absurd h (shaped_empty a)⟩⟩
      · rename_i j
        split at h
        · next e =>
          simp only [Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at e; subst e
          exact ⟨fun a => ⟨id, id⟩, fun d a => ⟨id, id⟩⟩
        · cases h
    | set e =>
      cases t <;> simp only [Sh.join, Option.some.injEq, reduceCtorEq] at h
      · subst h
        exact ⟨fun a => ⟨id, fun h => absurd h (shaped_empty a)⟩,
          fun d a => ⟨id, fun h => absurd h (shaped_empty a)⟩⟩
      · rename_i f
        cases hg : e.join f with
        | none => rw [hg] at h; cases h
        | some g =>
          rw [hg] at h; cases h
          have ihe := (ih e f g (by simp at hn; omega) hg).1
          have A : ∀ a, (Shaped (.set e) a → Shaped (.set g) a) ∧ (Shaped (.set f) a → Shaped (.set g) a) := by
            intro a
            constructor <;> intro ha <;> cases a <;> simp only [Shaped] at ha ⊢ <;> intro x hx
            · exact (ihe x).1 (ha x hx)
            · exact (ihe x).2 (ha x hx)
          exact ⟨A, fun d a => ⟨val (fun _ => rfl) (fun _ => rfl) (fun a => (A a).1) d a,
            val (fun _ => rfl) (fun _ => rfl) (fun a => (A a).2) d a⟩⟩
    | fcn k r =>
      cases t <;> simp only [Sh.join, Option.some.injEq, reduceCtorEq] at h
      · subst h
        exact ⟨fun a => ⟨id, fun h => absurd h (shaped_empty a)⟩,
          fun d a => ⟨id, fun h => absurd h (shaped_empty a)⟩⟩
      · rename_i k' r'
        cases hk : k.join k' with
        | none => rw [hk] at h; cases h
        | some k'' =>
          cases hr : r.join r' with
          | none => rw [hk, hr] at h; cases h
          | some r'' =>
            rw [hk, hr] at h; cases h
            have ihk := (ih k k' k'' (by simp at hn; omega) hk).1
            have ihr := (ih r r' r'' (by simp at hn; omega) hr).2
            have A : ∀ a, (Shaped (.fcn k r) a → Shaped (.fcn k'' r'') a) ∧
                (Shaped (.fcn k' r') a → Shaped (.fcn k'' r'') a) := by
              intro a
              constructor <;> intro ha <;> cases a <;> simp only [Shaped] at ha ⊢ <;> intro p hp
              · exact ⟨(ihk p.1).1 (ha p hp).1, (ihr _ p.2).1 (ha p hp).2⟩
              · exact ⟨(ihk p.1).2 (ha p hp).1, (ihr _ p.2).2 (ha p hp).2⟩
            exact ⟨A, fun d a => ⟨val (fun _ => rfl) (fun _ => rfl) (fun a => (A a).1) d a,
              val (fun _ => rfl) (fun _ => rfl) (fun a => (A a).2) d a⟩⟩
    | all v =>
      cases t <;> simp only [Sh.join, Option.some.injEq, reduceCtorEq] at h
      · rename_i w
        cases hg : v.join w with
        | none => rw [hg] at h; cases h
        | some g =>
          rw [hg] at h; cases h
          have ihv := (ih v w g (by simp at hn; omega) hg).1
          exact ⟨fun a => ⟨fun h => absurd h (shaped_all v a), fun h => absurd h (shaped_all w a)⟩,
            fun d a => ⟨(ihv a).1, (ihv a).2⟩⟩
      · rename_i d w r
        cases hg : v.join w with
        | none => rw [hg] at h; cases h
        | some g =>
          cases hr : (Sh.all v).join (r.erase d) with
          | none => rw [hg, hr] at h; cases h
          | some rest =>
            rw [hg, hr] at h; cases h
            have ihv := (ih v w g (by simp at hn; omega) hg).1
            have ihr := (ih (.all v) (r.erase d) rest
              (by have := Sh.erase_size r d; simp at hn ⊢; omega) hr).2
            refine ⟨fun a => ⟨fun h => absurd h (shaped_all v a), fun h => absurd h (shaped_key d w r a)⟩,
              fun e a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
            · simp only [Sh.at] at ha ⊢
              split
              · exact (ihv a).1 ha
              · exact (ihr e a).1 ha
            · simp only [Sh.at] at ha ⊢
              split
              · next de => rw [if_pos de] at ha; exact (ihv a).2 ha
              · next de => rw [if_neg de] at ha; exact (ihr e a).2 (by rw [Sh.erase_at r de]; exact ha)
    | key c v r =>
      have go : ∀ t : Sh, sizeOf (Sh.key c v r) + sizeOf t < n + 1 →
          (do pure (.key c (← v.join (t.at c)) (← r.join (t.erase c)))) = some u →
          (∀ d a, (Shaped ((Sh.key c v r).at d) a → Shaped (u.at d) a) ∧ (Shaped (t.at d) a → Shaped (u.at d) a)) := by
        intro t hn h
        cases hg : v.join (t.at c) with
        | none => rw [hg] at h; cases h
        | some g =>
          cases hr : r.join (t.erase c) with
          | none => rw [hg, hr] at h; cases h
          | some rest =>
            rw [hg, hr] at h; cases h
            have ihv := (ih v (t.at c) g (by have := Sh.at_size t c; simp at hn; omega) hg).1
            have ihr := (ih r (t.erase c) rest (by have := Sh.erase_size t c; simp at hn; omega) hr).2
            intro d a
            constructor <;> intro ha <;> simp only [Sh.at] at ha ⊢
            · split
              · next cd => rw [if_pos cd] at ha; exact (ihv a).1 ha
              · next cd => rw [if_neg cd] at ha; exact (ihr d a).1 ha
            · split
              · next cd => subst cd; exact (ihv a).2 ha
              · next cd => exact (ihr d a).2 (by rw [Sh.erase_at t cd]; exact ha)
      cases t with
      | all w =>
        simp only [Sh.join] at h
        exact ⟨fun a => ⟨fun h => absurd h (shaped_key c v r a), fun h => absurd h (shaped_all w a)⟩,
          go _ hn h⟩
      | key d w r' =>
        simp only [Sh.join] at h
        exact ⟨fun a => ⟨fun h => absurd h (shaped_key c v r a), fun h => absurd h (shaped_key d w r' a)⟩,
          go _ hn h⟩
      | empty | atom _ | set _ | fcn _ _ => simp [Sh.join] at h

theorem join_shaped {s t u : Sh} (h : s.join t = some u) (a : Val) :
    (Shaped s a → Shaped u a) ∧ (Shaped t a → Shaped u a) :=
  (join_shaped_n _ s t u (Nat.lt_succ_self _) h).1 a

theorem join_at {s t u : Sh} (h : s.join t = some u) (d : List Int) (a : Val) :
    (Shaped (s.at d) a → Shaped (u.at d) a) ∧ (Shaped (t.at d) a → Shaped (u.at d) a) :=
  (join_shaped_n _ s t u (Nat.lt_succ_self _) h).2 d a

theorem shape_shaped_n : ∀ n,
    (∀ v : Val, sizeOf v < n → ∀ s, v.shape = some s → Shaped s v) ∧
    (∀ l : List Val, sizeOf l < n → ∀ s, shapeL l = some s → ∀ u ∈ l, Shaped s u) ∧
    (∀ g : List (Val × Val), sizeOf g < n → ∀ s, shapeK g = some s → ∀ p ∈ g, Shaped s p.1) ∧
    (∀ g : List (Val × Val), sizeOf g < n → ∀ s, shapeV g = some s → ∀ p ∈ g, Shaped s p.2) ∧
    (∀ g : List (Val × Val), sizeOf g < n → g.Pairwise (fun p q => p.1.code ≠ q.1.code) →
      ∀ r, rowOf g = some r → ∀ p ∈ g, Shaped (r.at p.1.code) p.2)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨iv, il, ik, iw, ir⟩ := shape_shaped_n n
    refine ⟨fun v hn s h => ?_, fun l hn s h => ?_, fun g hn s h => ?_, fun g hn s h => ?_,
      fun g hn hd s h => ?_⟩
    · cases v with
      | set l =>
        rw [Val.shape] at h
        cases hl : shapeL l with
        | none => rw [hl] at h; cases h
        | some e =>
          rw [hl] at h; cases h
          simp only [Shaped]
          exact il l (by simp at hn; omega) e hl
      | fcn g =>
        rw [Val.shape] at h
        cases hk : shapeK g with
        | none => rw [hk] at h; cases h
        | some k =>
          have hg : sizeOf g < n := by simp at hn; omega
          cases hw : shapeV g with
          | some w =>
            rw [hk, hw] at h; cases h
            simp only [Shaped]
            exact fun p hp => ⟨ik g hg k hk p hp, iw g hg w hw p hp⟩
          | none =>
            by_cases hc : inChain (fun p q => beforeV p.1 q.1 && p.1.ground) g = true
            · have ha : g.Pairwise (fun p q => p.1.code ≠ q.1.code) :=
                (inChain_pairwise (α := Val × Val) (R := fun p q => Before p.1.code q.1.code ∧ p.1.ground = true)
                  (fun a b e => by
                    simp only [Bool.and_eq_true] at e
                    exact ⟨before_iff.1 (beforeV_eq _ _ ▸ e.1), e.2⟩)
                  (fun _ _ _ h1 h2 => ⟨before_trans h1.1 h2.1, h1.2⟩) hc).imp
                  fun {p q} (h : Before p.1.code q.1.code ∧ p.1.ground = true) (e : p.1.code = q.1.code) =>
                    List.lt_irrefl _ (h.1.2 e ▸ code_lt_six h.2)
              cases hr : rowOf g with
              | none => rw [hk, hw, if_pos hc, hr] at h; cases h
              | some r =>
                rw [hk, hw, if_pos hc, hr] at h; cases h
                simp only [Shaped]
                exact fun p hp => ⟨ik g hg k hk p hp, ir g hg ha r hr p hp⟩
            · rw [hk, hw, if_neg hc] at h; cases h
      | lazy _ => rw [Val.shape] at h; cases h
      | bool _ | int _ | str _ | model _ =>
        unfold Val.shape at h; cases h; simp [Shaped, Val.kind]
    · cases l with
      | nil => intro u hu; cases hu
      | cons a l =>
        rw [shapeL] at h
        cases ha : a.shape with
        | none => rw [ha] at h; cases h
        | some t =>
          cases hl : shapeL l with
          | none => rw [ha, hl] at h; cases h
          | some r =>
            rw [ha, hl] at h
            simp only [List.cons.sizeOf_spec] at hn
            intro u hu
            rcases List.mem_cons.1 hu with rfl | hu
            · exact (join_shaped h u).1 (iv u (by omega) t ha)
            · exact (join_shaped h u).2 (il l (by omega) r hl u hu)
    · cases g with
      | nil => intro u hu; cases hu
      | cons q g =>
        rw [shapeK] at h
        cases ha : q.1.shape with
        | none => rw [ha] at h; cases h
        | some t =>
          cases hl : shapeK g with
          | none => rw [ha, hl] at h; cases h
          | some r =>
            rw [ha, hl] at h
            have hq : sizeOf q.1 < sizeOf q := by cases q; simp; omega
            simp only [List.cons.sizeOf_spec] at hn
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · exact (join_shaped h p.1).1 (iv p.1 (by omega) t ha)
            · exact (join_shaped h p.1).2 (ik g (by omega) r hl p hp)
    · cases g with
      | nil => intro u hu; cases hu
      | cons q g =>
        rw [shapeV] at h
        cases ha : q.2.shape with
        | none => rw [ha] at h; cases h
        | some t =>
          cases hl : shapeV g with
          | none => rw [ha, hl] at h; cases h
          | some r =>
            rw [ha, hl] at h
            have hq : sizeOf q.2 < sizeOf q := by cases q; simp; omega
            simp only [List.cons.sizeOf_spec] at hn
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · exact (join_shaped h p.2).1 (iv p.2 (by omega) t ha)
            · exact (join_shaped h p.2).2 (iw g (by omega) r hl p hp)
    · cases g with
      | nil => intro u hu; cases hu
      | cons q g =>
        rw [rowOf] at h
        cases ha : q.2.shape with
        | none => rw [ha] at h; cases h
        | some t =>
          cases hl : rowOf g with
          | none => rw [ha, hl] at h; cases h
          | some r =>
            rw [ha, hl] at h; cases h
            have hq : sizeOf q.2 < sizeOf q := by cases q; simp; omega
            simp only [List.cons.sizeOf_spec] at hn
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · simp only [Sh.at, if_true]
              exact iv p.2 (by omega) t ha
            · simp only [Sh.at, if_neg (List.rel_of_pairwise_cons hd hp)]
              exact ir g (by omega) (List.Pairwise.of_cons hd) r hl p hp

theorem shape_shaped {v : Val} {s : Sh} (h : v.shape = some s) : Shaped s v :=
  (shape_shaped_n _).1 v (Nat.lt_succ_self _) s h

theorem Shaped.ground : ∀ {s : Sh} {v : Val}, Shaped s v → v.ground = true
  | .atom k, v, h => by cases v <;> simp [Shaped, Val.kind] at h <;> simp [Val.ground]
  | .set e, v, h => by
    cases v <;> simp only [Shaped] at h
    exact (ground_set _).2 fun a ha => Shaped.ground (h a ha)
  | .fcn k r, v, h => by
    cases v <;> simp only [Shaped] at h
    exact (ground_fcn _).2 fun p hp => ⟨Shaped.ground (h p hp).1, Shaped.ground (h p hp).2⟩
  | .empty, _, h | .all _, _, h | .key _ _ _, _, h => by simp [Shaped] at h
termination_by s => sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Sh.at_size r p.1.code; omega)

theorem cmp_eq_iff {a b : Val} (ga : a.ground) (gb : b.ground) : a.cmp b = .eq ↔ a = b := by
  constructor
  · intro h
    have := ord3_cmp ga gb
    rw [h] at this
    exact enc_inj ga gb this
  · rintro rfl
    have := ord3_cmp ga ga
    cases e : a.cmp a <;> rw [e] at this <;> simp only [Ord3] at this
    · exact absurd (by simpa using this [] []) (List.lt_irrefl _)
    · exact absurd (by simpa using this [] []) (List.lt_irrefl _)

theorem anyOf_map_ok {α} {f : α → M Bool} {g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok (g a)) →
    anyOf (l.map f) = .ok (l.any g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, anyOf_cons, h a (.head _), anyOf_map_ok fun b hb => h b (.tail _ hb)]
    cases hg : g a <;> simp [anyStep, hg]

theorem allOf_of_true {l : List (M Bool)} (h : ∀ m ∈ l, m = .ok true) : allOf l = .ok true := by
  unfold allOf
  rw [anyOf_of_false fun m hm => by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm; rw [h r hr]; rfl]
  rfl

theorem allOf_map_ok {α} {f : α → M Bool} {g : α → Bool} {l : List α} (h : ∀ a ∈ l, f a = .ok (g a)) :
    allOf (l.map f) = .ok (l.all g) := by
  by_cases e : l.all g = true
  · rw [e]
    refine allOf_of_true fun m hm => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [h a ha, (List.all_eq_true.1 e) a ha]
  · simp only [Bool.not_eq_true] at e
    rw [e]
    obtain ⟨a, ha, hg⟩ := List.all_eq_false.1 e
    exact allOf_of_false (List.mem_map.2 ⟨a, ha, by rw [h a ha]; simpa using hg⟩)

/-- `lookupIn` of a key `=` tells from each other key, in a graph of keys apart. -/
theorem lookupIn_of (c : Ctx) (a : Val) : ∀ (g : List (Val × Val)) (r : Val),
    (∀ q ∈ g, c.eq a q.1 = .ok (decide (a = q.1))) → (a, r) ∈ g → g.Pairwise (fun p q => p.1 ≠ q.1) →
    c.lookupIn a g = .ok r
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | (k, v) :: g, r, he, hm, hp => by
    rw [Ctx.lookupIn, he _ (.head _)]
    by_cases hak : a = k
    · subst hak
      rcases List.mem_cons.1 hm with e | hm
      · cases e; simp; rfl
      · exact absurd rfl ((List.pairwise_cons.1 hp).1 (a, r) hm)
    · simp only [hak, decide_false, bind, Except.bind, Bool.false_eq_true, ite_false]
      exact lookupIn_of c a g r (fun q hq => he q (.tail _ hq))
        ((List.mem_cons.1 hm).resolve_left fun e => hak (Prod.mk.inj e).1) (List.pairwise_cons.1 hp).2

theorem keys_apart {g : List (Val × Val)} (hg : ∀ p ∈ g, p.1.ground)
    (h : g.Pairwise fun p q => Before p.1.code q.1.code) : g.Pairwise fun p q => p.1 ≠ q.1 :=
  (strict_fst hg h).imp fun {p q} hl e => by rw [e] at hl; exact List.lt_irrefl _ hl

theorem key_unique {g : List (Val × Val)} (hg : ∀ p ∈ g, p.1.ground)
    (h : g.Pairwise fun p q => Before p.1.code q.1.code) {p q} (hp : p ∈ g) (hq : q ∈ g) (e : p.1 = q.1) :
    p = q := by
  rcases pairwise_or (strict_fst hg h) hp hq with r | r | r
  · exact r
  · rw [e] at r; exact absurd r (List.lt_irrefl _)
  · rw [e] at r; exact absurd r (List.lt_irrefl _)

theorem equal_atom_shape (c : Ctx) {k} {a b : Val} (ha : Shaped (.atom k) a) (hb : Shaped (.atom k) b) :
    c.equal a b = .ok (decide (a = b)) := by
  simp only [Shaped] at ha hb
  cases a <;> cases b <;> simp only [Val.kind] at ha hb <;> (try omega) <;>
    simp [Ctx.equal, pure, Except.pure] <;> exact Bool.eq_iff_iff.2 (by simp)

theorem equal_set_shape (O w) (e : Sh)
    (ih : ∀ n u v, e.need ≤ n → Shaped e u → Shaped e v → Canon u → Canon v →
      (tie O w n).equal u v = .ok (decide (u = v))) :
    ∀ n x y, (Sh.set e).need ≤ n → Shaped (.set e) (.set x) → Shaped (.set e) (.set y) →
      Canon (.set x) → Canon (.set y) → (tie O w n).equal (.set x) (.set y) = .ok (decide (Val.set x = Val.set y)) := by
  intro n x y hn hx hy cx cy
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp only [Sh.need] at hn; omega⟩
  simp only [Sh.need] at hn
  simp only [Shaped] at hx hy
  cases cx with | set ex px => cases cy with | set ey py =>
  have mem : ∀ {u l}, Shaped e u → Canon u → (∀ v ∈ l, Shaped e v ∧ Canon v) →
      (tie O w (m + 2)).mem u (.set l) = .ok (decide (u ∈ l)) := by
    intro u l hu cu hl
    show (tie O w (m + 1)).member u (.set l) = _
    simp only [Ctx.member]
    rw [anyOf_map_ok (f := (tie O w (m + 1)).eq u) (g := fun v => decide (u = v)) fun v hv =>
      ih m u v (by omega) hu (hl v hv).1 cu (hl v hv).2]
    exact congrArg Except.ok (Bool.eq_iff_iff.2 (by simp [List.any_eq_true]))
  rw [Ctx.equal_set]
  by_cases hxy : x = y
  · subst hxy
    simp only [decide_true]
    refine allOf_of_true fun r hr => ?_
    rcases List.mem_cons.1 hr with rfl | hr
    · simp; rfl
    · rcases List.mem_append.1 hr with hr | hr <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr <;>
        rw [mem (hx u hu) (ex u hu) fun v hv => ⟨hx v hv, ex v hv⟩] <;> simp [hu]
  · have gx : ∀ a ∈ x, a.ground := fun a ha => Shaped.ground (hx a ha)
    have gy : ∀ a ∈ y, a.ground := fun a ha => Shaped.ground (hy a ha)
    have : ¬ ∀ a, a ∈ x ↔ a ∈ y := fun h =>
      hxy (sorted_unique (R := fun a b : Val => a.code < b.code) (fun a => List.lt_irrefl _)
        (fun _ _ => List.lt_asymm) (strict gx px) (strict gy py) h)
    have hne : Val.set x ≠ Val.set y := fun h => hxy (Val.set.inj h)
    simp only [hne, decide_false]
    apply allOf_of_false
    apply List.mem_cons_of_mem
    by_cases h1 : ∀ a ∈ x, a ∈ y
    · have : ∃ a ∈ y, a ∉ x := by
        refine Classical.byContradiction fun h2 => this fun a => ⟨h1 a, fun ha => ?_⟩
        exact Classical.byContradiction fun hn => h2 ⟨a, ha, hn⟩
      obtain ⟨a, ha, hn⟩ := this
      refine List.mem_append_right _ (List.mem_map.2 ⟨a, ha, ?_⟩)
      rw [mem (hy a ha) (ey a ha) fun v hv => ⟨hx v hv, ex v hv⟩]; simp [hn]
    · obtain ⟨a, ha, hn⟩ : ∃ a ∈ x, a ∉ y :=
        Classical.byContradiction fun h2 => h1 fun a ha => Classical.byContradiction fun hn => h2 ⟨a, ha, hn⟩
      refine List.mem_append_left _ (List.mem_map.2 ⟨a, ha, ?_⟩)
      rw [mem (hx a ha) (ex a ha) fun v hv => ⟨hy v hv, ey v hv⟩]; simp [hn]

theorem equal_fcn_shape (O w) (k v : Sh)
    (ihk : ∀ n a b, k.need ≤ n → Shaped k a → Shaped k b → Canon a → Canon b →
      (tie O w n).equal a b = .ok (decide (a = b)))
    (ihv : ∀ d n a b, (v.at d).need ≤ n → Shaped (v.at d) a → Shaped (v.at d) b → Canon a → Canon b →
      (tie O w n).equal a b = .ok (decide (a = b))) :
    ∀ n x y, (Sh.fcn k v).need ≤ n → Shaped (.fcn k v) (.fcn x) → Shaped (.fcn k v) (.fcn y) →
      Canon (.fcn x) → Canon (.fcn y) → (tie O w n).equal (.fcn x) (.fcn y) = .ok (decide (Val.fcn x = Val.fcn y)) := by
  intro n x y hn hx hy cx cy
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp only [Sh.need] at hn; omega⟩
  simp only [Sh.need] at hn
  have hsx := hx; have hsy := hy
  simp only [Shaped] at hx hy
  cases cx with | fcn xk xv px => cases cy with | fcn yk yv py =>
  have gx : ∀ p ∈ x, p.1.ground := fun p hp => Shaped.ground (hx p hp).1
  have gy : ∀ p ∈ y, p.1.ground := fun p hp => Shaped.ground (hy p hp).1
  have keys : ∀ (g : List (Val × Val)), (∀ p ∈ g, Shaped k p.1 ∧ Shaped (v.at p.1.code) p.2) → (∀ p ∈ g, Canon p.1) →
      g.Pairwise (fun p q => Before p.1.code q.1.code) →
      Shaped (.set k) (.set (g.map Prod.fst)) ∧ Canon (.set (g.map Prod.fst)) := fun g hg ck pg =>
    ⟨by simp only [Shaped]; intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact (hg p hp).1,
     .set (fun a ha => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact ck p hp) (List.pairwise_map.2 pg)⟩
  have kx := keys x hx xk px
  have ky := keys y hy yk py
  have hk := equal_set_shape O w k ihk (m + 1) _ _ (by simp only [Sh.need]; omega) kx.1 ky.1 kx.2 ky.2
  simp only [Ctx.equal]
  show (do if !(← (tie O w (m + 1)).equal (.set (x.map Prod.fst)) (.set (y.map Prod.fst))) then return false
           allOf (x.map fun (k, v) => do (tie O w (m + 1)).equal v (← part ((tie O w (m + 1)).apply (.fcn y) k)))) = _
  rw [hk]
  by_cases hkey : x.map Prod.fst = y.map Prod.fst
  · simp only [hkey, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind]
    refine (allOf_map_ok (l := x) (g := fun p => decide (p ∈ y)) ?_).trans ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨q, hq, hqa⟩ := List.mem_map.1 (hkey ▸ List.mem_map.2 ⟨_, hp, rfl⟩ : a ∈ y.map Prod.fst)
      obtain ⟨a', r⟩ := q
      simp only at hqa; subst hqa
      have hl : (tie O w (m + 1)).apply (.fcn y) a' = .ok r := by
        show (tie O w (m + 1)).lookupIn a' y = _
        refine lookupIn_of _ a' y r (fun q hq' => ?_) hq (keys_apart gy py)
        show (tie O w m).equal a' q.1 = _
        exact ihk m a' q.1 (by omega) (hx _ hp).1 (hy q hq').1 (xk _ hp) (yk q hq')
      simp only [hl, soft_pure]
      rw [ihv _ (m + 1) b r (Nat.le_trans (Sh.at_need v _) (by omega)) (hx _ hp).2 (hy _ hq).2 (xv _ hp) (yv _ hq)]
      exact congrArg Except.ok (decide_eq_decide.2
        ⟨fun e => by rw [e]; exact hq, fun h => (Prod.mk.inj (key_unique gy py h hq rfl)).2⟩)
    congr 1
    refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => ?_⟩
    · have hin : ∀ p ∈ x, p ∈ y := fun p hp => by simpa using (List.all_eq_true.1 h) p hp
      refine decide_eq_true (congrArg Val.fcn (sorted_unique (R := fun p q : Val × Val => p.1.code < q.1.code)
        (fun a => List.lt_irrefl _) (fun _ _ => List.lt_asymm) (strict_fst gx px) (strict_fst gy py)
        fun q => ⟨hin q, fun hq => ?_⟩))
      obtain ⟨p, hp, e⟩ := List.mem_map.1 (hkey.symm ▸ List.mem_map.2 ⟨_, hq, rfl⟩ : q.1 ∈ x.map Prod.fst)
      rw [← key_unique gy py (hin p hp) hq e]; exact hp
    · have e : x = y := Val.fcn.inj (of_decide_eq_true h)
      subst e
      simp
  · have hne : Val.fcn x ≠ Val.fcn y := fun h => hkey (by rw [Val.fcn.inj h])
    have hs : Val.set (x.map Prod.fst) ≠ Val.set (y.map Prod.fst) := fun h => hkey (Val.set.inj h)
    simp [hne, hs, bind, Except.bind, pure, Except.pure]

/-- Two values of one shape in order, compared deep enough, are `=` where
they are the same value. -/
theorem equal_shape (O w) : ∀ (s : Sh) (n : Nat) (a b : Val), s.need ≤ n → Shaped s a → Shaped s b →
    Canon a → Canon b → (tie O w n).equal a b = .ok (decide (a = b))
  | .empty, _, _, _, _, h, _, _, _ | .all _, _, _, _, _, h, _, _, _ | .key _ _ _, _, _, _, _, h, _, _, _ => by
    simp [Shaped] at h
  | .atom _, _, _, _, _, ha, hb, _, _ => equal_atom_shape _ ha hb
  | .set e, n, a, b, hn, ha, hb, ca, cb => by
    cases a <;> try (simp [Shaped] at ha; done)
    cases b <;> try (simp [Shaped] at hb; done)
    exact equal_set_shape O w e (equal_shape O w e) n _ _ hn ha hb ca cb
  | .fcn k v, n, a, b, hn, ha, hb, ca, cb => by
    cases a <;> try (simp [Shaped] at ha; done)
    cases b <;> try (simp [Shaped] at hb; done)
    exact equal_fcn_shape O w k v (equal_shape O w k) (fun d => equal_shape O w (v.at d)) n _ _ hn ha hb ca cb
termination_by s => sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Sh.at_size v d; omega)

/-! ### A list of values of one shape in order, each once -/

theorem nub_sublist {α : Type} : ∀ (l : List (List Int × α)), (sortBy.nub l).Sublist l
  | [] => by simp [sortBy.nub]
  | p :: l => by
    rw [sortBy.nub]
    exact ((nub_sublist _).trans (List.dropWhile_suffix _).sublist).cons₂ p
termination_by l => l.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

/-- `sortBy` keeps each of a list whose keys differ, each but `[6]`. -/
theorem sortBy_apart {α : Type} (k : α → List Int) {l : List α} (h : (sortBy k l).length = l.length) :
    l.Pairwise fun a b => k a ≠ k b ∨ k a = [6] := by
  unfold sortBy at h
  rw [List.length_map] at h
  have hp := List.mergeSort_perm (l.map fun a => (k a, a)) fun p q => decide (p.1 ≤ q.1)
  have he := (nub_sublist _).eq_of_length (h.trans (by rw [hp.length_eq, List.length_map]))
  have hs := List.pairwise_mergeSort (le := fun p q : List Int × α => decide (p.1 ≤ q.1))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact List.le_trans h1 h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _)
    (l.map fun a => (k a, a))
  have hb := pairwise_nub (by simpa using hs)
  rw [he] at hb
  have := (hp.pairwise_iff (R := fun p q : List Int × α => p.1 ≠ q.1 ∨ p.1 = [6])
    fun {p q} r => by
      by_cases e : p.1 = q.1
      · rw [e] at r; exact .inr (r.resolve_left (· rfl))
      · exact .inl (Ne.symm e)).1
    (hb.imp fun {p q} r => by
      by_cases e : p.1 = q.1
      · exact .inr (r.2 e)
      · exact .inl e)
  exact List.pairwise_map.1 this

/-- `c.eq` compares two values of one shape in order, of a shape `c`
compares deep enough, as `cmp` does. -/
def Ctx.EqShape (c : Ctx) (k : Nat) : Prop :=
  ∀ s a b, s.need < k → Shaped s a → Shaped s b → Canon a → Canon b → c.eq a b = .ok (decide (a = b))

theorem eqShape_tie (O w) : ∀ n, (tie O w n).EqShape n
  | 0 => fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => fun s a b h sa sb ca cb => equal_shape O w s n a b (by omega) sa sb ca cb

theorem shapeL_shaped {l : List Val} {s : Sh} (h : shapeL l = some s) : ∀ u ∈ l, Shaped s u :=
  (shape_shaped_n _).2.1 l (Nat.lt_succ_self _) s h

end

namespace Ctx
variable (c : Ctx)

/-- `distinct` of values `cmp` compares as `c.eq` does. -/
def dedupV (vs : List Val) : List Val :=
  vs.foldl (fun out v => if out.any (v.cmp · == .eq) then out else out ++ [v]) []

theorem distinct_cmp {vs : List Val} (h : ∀ v ∈ vs, ∀ u ∈ vs, c.eq v u = .ok (v.cmp u == .eq)) :
    c.distinct vs = .ok (dedupV vs) := by
  suffices ∀ l out : List Val, (∀ u ∈ out, u ∈ vs) → (∀ v ∈ l, v ∈ vs) →
      l.foldlM (fun out v => do pure (if ← settle (anyOf (out.map (c.eq v))) then out else out ++ [v])) out =
        .ok (l.foldl (fun out v => if out.any (v.cmp · == .eq) then out else out ++ [v]) out) from
    this vs [] (fun _ h => nomatch h) fun _ h => h
  intro l
  induction l with
  | nil => intro out _ _; rfl
  | cons v l ih =>
    intro out ho hl
    rw [List.foldlM_cons, List.foldl_cons,
      anyOf_map_ok (g := (v.cmp · == .eq)) fun u hu => h v (hl v (.head _)) u (ho u hu)]
    simp only [soft_pure, bind, Except.bind, pure, Except.pure]
    apply ih
    · intro u hu
      split at hu
      · exact ho u hu
      · rcases List.mem_append.1 hu with hu | hu
        · exact ho u hu
        · rw [List.mem_singleton.1 hu]; exact hl v (.head _)
    · exact fun u hu => hl u (.tail _ hu)

/-- `distinct`, of values of one shape in order: a list that sorting
keeps whole kept as it is, its values each differing from the others,
else the first of each value kept, compared with `cmp`. -/
def distinctF (k : Nat) (vs : List Val) : M (List Val) :=
  if vs.length < 8 then c.distinct vs else
  match shapeL vs with
  | some u => if u.need < k && vs.all Val.inOrder then
                if (sortV id vs).length == vs.length then .ok vs else .ok (dedupV vs)
              else c.distinct vs
  | none => c.distinct vs

open Classical in
theorem distinctF_eq {k} (h : c.EqShape k) : c.distinctF k = c.distinct := by
  funext vs
  unfold distinctF
  split
  · rfl
  split
  · next u hu =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨hn, hi⟩ := hc
      have sh := shapeL_shaped hu
      have he : ∀ a ∈ vs, ∀ b ∈ vs, c.eq a b = .ok (decide (a = b)) := fun a ha b hb =>
        h u a b hn (sh a ha) (sh b hb) (inOrder_canon a (hi a ha)) (inOrder_canon b (hi b hb))
      split
      · next hl =>
        simp only [beq_iff_eq] at hl
        rw [sortV_eq] at hl
        refine (distinct_apart c ((sortBy_apart Val.code hl).imp_of_mem fun {a b} ha hb r => ?_)).symm
        have ne : b ≠ a := fun e => by
          subst e
          rcases r with r | r
          · exact r rfl
          · exact absurd (r ▸ code_lt_six (sh b ha).ground) (List.lt_irrefl _)
        rw [he b hb a ha]
        simp [ne]
      · refine (distinct_cmp c fun a ha b hb => ?_).symm
        rw [he a ha b hb]
        congr 1
        by_cases e : a = b
        · subst e; simp [(cmp_eq_iff (sh a ha).ground (sh a ha).ground).2 rfl]
        · have : a.cmp b ≠ .eq := fun h => e ((cmp_eq_iff (sh a ha).ground (sh b hb).ground).1 h)
          simp [e, this]
    · rfl
  · rfl

/-- `mkSet`, through `distinctF`. -/
def mkSetF (k : Nat) (vs : List Val) : M Val :=
  if vs.length > limit then unknown "a set too large to enumerate" else .set <$> c.distinctF k vs

theorem mkSetF_eq {k} (h : c.EqShape k) : c.mkSetF k = c.mkSet := by
  funext vs; simp only [mkSetF, mkSet, c.distinctF_eq h]

/-- `v`, of one shape in order, is an element of `l` by `cmp`: then it
is in `l` whatever the other elements are. -/
def hitS (k : Nat) (v : Val) (l : List Val) : Bool :=
  match v.shape with
  | some s => s.need < k && v.inOrder && l.any fun x => v.cmp x == .eq && x.ground
  | none => false

theorem anyOf_of_mem_true : ∀ {l : List (M Bool)}, Except.ok true ∈ l → anyOf l = .ok true
  | [], h => nomatch h
  | m :: l, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e; rfl
    · have ih := anyOf_of_mem_true h
      match m with
      | .ok true => rfl
      | .ok false => simp only [anyOf, ih]
      | .error e => simp only [anyOf, ih]; rfl

theorem member_hitS {k} (h : c.EqShape k) {v : Val} {l : List Val} (e : hitS k v l = true) :
    c.member v (.set l) = .ok true := by
  unfold hitS at e
  split at e
  · next s hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at e
    obtain ⟨⟨hn, hv⟩, x, hx, hc, hg⟩ := e
    have sv := shape_shaped hs
    have ex : v = x := (cmp_eq_iff sv.ground hg).1 hc
    subst ex
    simp only [member]
    apply anyOf_of_mem_true
    refine List.mem_map.2 ⟨v, hx, ?_⟩
    rw [h s v v hn sv sv (inOrder_canon v hv) (inOrder_canon v hv)]
    simp
  · cases e

/-- `member` of a set enumerated, `v` and its elements of one shape in
order, read with `cmp`: first whether `v` is one of them, which needs no
other's shape. -/
def memberS (k : Nat) (v : Val) : Val → M Bool
  | .set l => if l.length < 8 then c.member v (.set l) else
    if hitS k v l then .ok true else match v.shape, shapeL l with
    | some s, some t => match s.join t with
      | some u => if u.need < k && v.inOrder && l.all Val.inOrder then .ok (l.any fun x => v.cmp x == .eq)
                  else c.member v (.set l)
      | none => c.member v (.set l)
    | _, _ => c.member v (.set l)
  | S => c.member v S

theorem memberS_eq {k} (h : c.EqShape k) : c.memberS k = c.member := by
  funext v S
  cases S <;> simp only [memberS]
  next l =>
  split
  · rfl
  split
  · next e => exact (c.member_hitS h e).symm
  split
  · next s t hs ht =>
    split
    · next u hu =>
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨⟨hn, hv⟩, hl⟩ := hc
        have sv := (join_shaped hu v).1 (shape_shaped hs)
        have sl := fun x hx => (join_shaped hu x).2 (shapeL_shaped ht x hx)
        simp only [member]
        rw [anyOf_map_ok (g := fun x => v.cmp x == .eq) fun x hx => by
          rw [h u v x hn sv (sl x hx) (inOrder_canon v hv) (inOrder_canon x (hl x hx))]
          congr 1
          by_cases e : v = x
          · subst e; simp [(cmp_eq_iff sv.ground sv.ground).2 rfl]
          · have : v.cmp x ≠ .eq := fun h => e ((cmp_eq_iff sv.ground (sl x hx).ground).1 h)
            simp [e, this]]
      · rfl
    · rfl
  · rfl

end Ctx

/-! ## Membership of a value of one kind of atoms -/

/-- `a = b` of two Booleans, numbers, strings or model values, of one kind. -/
def atomEq : Val → Val → Option Bool
  | .bool x, .bool y => some (x == y)
  | .int x, .int y => some (x == y)
  | .str x, .str y => some (x == y)
  | .model x, .model y => some (x == y)
  | _, _ => none

/-- Whether `v` equals an element of `l`, read up to the first equal one,
where each element before it is of `v`'s kind of atoms by `atomEq`. -/
def anyAtom (v : Val) : List Val → Option Bool
  | [] => some false
  | u :: l => match atomEq v u with
    | some true => some true
    | some false => anyAtom v l
    | none => none

/-! ## `v \in SUBSET S` of a set of up to 16 elements, without its subsets -/

/-- The subsets `SUBSET` enumerates. -/
def subsets (l : List Val) : List Val :=
  l.foldr (fun v acc => acc ++ acc.map (fun s => match s with | .set m => .set (v :: m) | s => s)) [.set []]

theorem subsets_mem : ∀ (l : List Val) (X : Val), X ∈ subsets l ↔ ∃ m, X = .set m ∧ m.Sublist l
  | [], X => by simp [subsets]
  | v :: l, X => by
    have ih := subsets_mem l
    show X ∈ subsets l ++ (subsets l).map _ ↔ _
    simp only [List.mem_append, List.mem_map, List.sublist_cons_iff]
    constructor
    · rintro (hx | ⟨Y, hY, rfl⟩)
      · obtain ⟨m, rfl, hm⟩ := (ih X).1 hx; exact ⟨m, rfl, .inl hm⟩
      · obtain ⟨m, rfl, hm⟩ := (ih Y).1 hY; exact ⟨v :: m, rfl, .inr ⟨m, rfl, hm⟩⟩
    · rintro ⟨m, rfl, hm | ⟨r, rfl, hr⟩⟩
      · exact .inl ((ih _).2 ⟨m, rfl, hm⟩)
      · exact .inr ⟨.set r, (ih _).2 ⟨r, rfl, hr⟩, rfl⟩

/-- Whether `xs` is a sublist of `l`, read with `cmp`. -/
def sublC : List Val → List Val → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: l => if x.cmp y == .eq then sublC xs l else sublC (x :: xs) l

theorem sublC_iff : ∀ {xs l : List Val}, (∀ x ∈ xs, x.ground) → (∀ y ∈ l, y.ground) →
    (sublC xs l = true ↔ xs.Sublist l)
  | [], _, _, _ => by simp [sublC]
  | _ :: _, [], _, _ => by simp [sublC]
  | x :: xs, y :: l, hx, hy => by
    have gx := hx x (.head _)
    have gy := hy y (.head _)
    by_cases e : x = y
    · subst e
      have : (x.cmp x == .eq) = true := by simp [(cmp_eq_iff gx gx).2 rfl]
      rw [sublC]; simp only [this, ↓reduceIte]
      rw [sublC_iff (fun u hu => hx u (.tail _ hu)) (fun u hu => hy u (.tail _ hu)),
        List.cons_sublist_cons]
    · have : (x.cmp y == .eq) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => e ((cmp_eq_iff gx gy).1 h)
      rw [sublC]; simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [sublC_iff hx (fun u hu => hy u (.tail _ hu)),
        List.sublist_cons_iff]
      simp [e]

theorem canon_sublist {l m : List Val} (hl : Canon (.set l)) (hm : m.Sublist l) : Canon (.set m) := by
  cases hl with
  | set hc hs => exact .set (fun a ha => hc a (hm.subset ha)) (hs.sublist hm)

open Classical in
/-- `xs \in SUBSET l` is `xs` a sublist of `l`, of sets in order of one shape compared deep enough. -/
theorem member_subsets {p : Ctx} {k : Nat} (hk : p.EqShape k) {l xs : List Val} {e : Sh}
    (hlo : (Val.set l).inOrder = true) (hlg : (Val.set l).ground = true)
    (hxo : (Val.set xs).inOrder = true) (hxg : (Val.set xs).ground = true)
    (he : shapeL (xs ++ l) = some e) (hn : e.need + 2 < k) :
    p.member (.set xs) (Val.set (subsets l)).canon = .ok (sublC xs l) := by
  have cl := inOrder_canon _ hlo
  have gl := (ground_set l).1 hlg
  have gx := (ground_set xs).1 hxg
  have sh := shapeL_shaped he
  have shs : ∀ m : List Val, (∀ u ∈ m, u ∈ xs ++ l) → Shaped (.set e) (.set m) := fun m hm => by
    unfold Shaped; exact fun u hu => sh u (hm u hu)
  rw [canon_set]
  have hY : ∀ Y ∈ sortBy Val.code ((subsets l).attach.map fun ⟨a, _⟩ => a.canon),
      ∃ m, Y = .set m ∧ m.Sublist l := by
    intro Y hY
    obtain ⟨⟨Z, hZ⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy _ hY)
    obtain ⟨m, rfl, hm⟩ := (subsets_mem l Z).1 hZ
    exact ⟨m, canon_idem _ (canon_sublist cl hm), hm⟩
  simp only [Ctx.member]
  rw [anyOf_map_ok (g := fun Y => decide (Val.set xs = Y)) fun Y hYm => by
    obtain ⟨m, rfl, hm⟩ := hY Y hYm
    exact hk (.set e) _ _ (by simp only [Sh.need]; omega)
      (shs xs fun u hu => List.mem_append_left _ hu) (shs m fun u hu => List.mem_append_right _ (hm.subset hu))
      (inOrder_canon _ hxo) (canon_sublist cl hm)]
  congr 1
  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true, sublC_iff gx gl]
  constructor
  · rintro ⟨Y, hYm, hyy⟩
    obtain ⟨m, rfl, hm⟩ := hY Y hYm
    simp only [decide_eq_true_eq, Val.set.injEq] at hyy
    exact hyy ▸ hm
  · intro hs
    have hz : Val.set xs ∈ subsets l := (subsets_mem l _).2 ⟨xs, rfl, hs⟩
    obtain ⟨b, hb, hcode⟩ := sortBy_complete Val.code
      (List.mem_map.2 ⟨⟨_, hz⟩, List.mem_attach _ _, rfl⟩ :
        (Val.set xs).canon ∈ (subsets l).attach.map fun ⟨a, _⟩ => a.canon)
    rw [canon_idem _ (canon_sublist cl hs)] at hcode
    obtain ⟨m, rfl, hm⟩ := hY b hb
    have gm : (Val.set m).ground := (ground_set m).2 fun u hu => gl u (hm.subset hu)
    exact ⟨_, hb, by simp [code_inj gm hxg hcode]⟩

/-! ## `v \in [S -> T]` of sets enumerated, without the functions -/

/-- Whether the keys of `g` are `ks`, in turn, and each of its values an
element of `vs`, read with `cmp`. -/
def funC : List (Val × Val) → List Val → List Val → Bool
  | [], [], _ => true
  | p :: g, k :: ks, vs => p.1.cmp k == .eq && vs.any (p.2.cmp · == .eq) && funC g ks vs
  | _, _, _ => false

theorem funC_iff {vs : List Val} (hv : ∀ y ∈ vs, y.ground) :
    ∀ {g : List (Val × Val)} {ks : List Val}, (∀ p ∈ g, p.1.ground ∧ p.2.ground) → (∀ x ∈ ks, x.ground) →
      (funC g ks vs = true ↔ g.map Prod.fst = ks ∧ ∀ p ∈ g, p.2 ∈ vs)
  | [], [], _, _ => by simp [funC]
  | [], _ :: _, _, _ => by simp [funC]
  | _ :: _, [], _, _ => by simp [funC]
  | p :: g, k :: ks, hg, hk => by
    have g1 := (hg p (.head _)).1
    have g2 := (hg p (.head _)).2
    have ih := funC_iff hv (fun q hq => hg q (.tail _ hq)) (fun x hx => hk x (.tail _ hx))
    have hany : vs.any (p.2.cmp · == .eq) = true ↔ p.2 ∈ vs := by
      simp only [List.any_eq_true, beq_iff_eq]
      exact ⟨fun ⟨y, hy, e⟩ => (cmp_eq_iff g2 (hv y hy)).1 e ▸ hy, fun h => ⟨p.2, h, (cmp_eq_iff g2 g2).2 rfl⟩⟩
    simp only [funC, Bool.and_eq_true, beq_iff_eq, cmp_eq_iff g1 (hk k (.head _)), hany, ih, List.map_cons,
      List.cons.injEq, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem length_flatMap_cons {ts : List (List Val)} :
    ∀ vs : List Val, (vs.flatMap fun v => ts.map (v :: ·)).length = vs.length * ts.length
  | [] => by simp
  | v :: vs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_cons vs, List.length_map, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- `tuples` of `n` lists `vs`, of at most `limit` tuples: each list of
`n` elements of `vs`. -/
theorem tuples_replicate {vs : List Val} : ∀ n, vs.length ^ n ≤ limit →
    ∃ ts, Ctx.tuples (List.replicate n vs) = some ts ∧ ts.length = vs.length ^ n ∧
      ∀ t, t ∈ ts ↔ t.length = n ∧ ∀ x ∈ t, x ∈ vs
  | 0, _ => ⟨[[]], rfl, rfl, fun t => by cases t <;> simp⟩
  | n + 1, h => by
    have h' : vs.length ^ n ≤ limit := by
      rcases Nat.eq_zero_or_pos vs.length with e | e
      · rw [e]; cases n <;> simp [limit]
      · exact Nat.le_trans (Nat.pow_le_pow_right e (Nat.le_succ n)) h
    obtain ⟨ts, ht, hl, hm⟩ := tuples_replicate n h'
    refine ⟨vs.flatMap fun v => ts.map (v :: ·), ?_, ?_, ?_⟩
    · have e : vs.length * vs.length ^ n = vs.length ^ (n + 1) := (Nat.pow_succ' ..).symm
      rw [List.replicate_succ]
      simp only [Ctx.tuples, ht, bind, Option.bind, hl]
      rw [if_neg (by omega)]
    · rw [length_flatMap_cons, hl, Nat.pow_succ']
    · intro t
      simp only [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨v, hv, r, hr, rfl⟩
        have := (hm r).1 hr
        simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, hv, this.2⟩
      · intro ⟨hlen, hall⟩
        cases t with
        | nil => simp at hlen
        | cons v r =>
          simp only [List.length_cons, List.mem_cons, forall_eq_or_imp] at hlen hall
          exact ⟨v, hall.1, r, (hm r).2 ⟨by omega, hall.2⟩, rfl⟩

/-- `tuples` of `n` lists `vs`, of more than `limit` tuples: none. -/
theorem tuples_replicate_none {vs : List Val} : ∀ n, limit < vs.length ^ n →
    Ctx.tuples (List.replicate n vs) = none
  | 0, h => absurd h (by simp [limit])
  | n + 1, h => by
    rw [List.replicate_succ]
    simp only [Ctx.tuples, bind, Option.bind]
    by_cases hn : limit < vs.length ^ n
    · rw [tuples_replicate_none n hn]
    · obtain ⟨ts, ht, hl, -⟩ := tuples_replicate (vs := vs) n (by omega)
      have e : vs.length * vs.length ^ n = vs.length ^ (n + 1) := (Nat.pow_succ' ..).symm
      rw [ht]
      dsimp only
      rw [if_pos (by rw [hl]; omega)]

theorem zip_fst_sublist : ∀ (ks : List Val) (t : List Val), ((ks.zip t).map Prod.fst).Sublist ks
  | [], _ => by simp
  | _ :: _, [] => by simp
  | k :: ks, _ :: t => by simpa using (zip_fst_sublist ks t).cons_cons k

theorem canon_zip {ks t : List Val} (hk : Canon (.set ks)) (ht : ∀ y ∈ t, Canon y) : Canon (.fcn (ks.zip t)) := by
  cases hk with
  | set hc hs =>
    refine .fcn (fun p hp => hc _ (List.of_mem_zip hp).1) (fun p hp => ht _ (List.of_mem_zip hp).2) ?_
    have : ((ks.zip t).map Prod.fst).Pairwise fun a b => Before a.code b.code := hs.sublist (zip_fst_sublist ks t)
    exact (List.pairwise_map (f := Prod.fst)).1 this

open Classical in
/-- `g \in [ks -> vs]` is `funC`, of sets and a function in order, of one shape compared deep enough. -/
theorem member_funs {p : Ctx} {k : Nat} (hk : p.EqShape k) {ks vs : List Val} {g : List (Val × Val)} {kS vS : Sh}
    (hko : (Val.set ks).inOrder = true) (hkg : (Val.set ks).ground = true)
    (hvo : (Val.set vs).inOrder = true) (hvg : (Val.set vs).ground = true)
    (hgo : (Val.fcn g).inOrder = true) (hgg : (Val.fcn g).ground = true)
    (hK : shapeL (g.map Prod.fst ++ ks) = some kS) (hV : shapeL (g.map Prod.snd ++ vs) = some vS)
    (hn : (Sh.fcn kS (.all vS)).need < k) {ts : List (List Val)}
    (ht : ∀ t, t ∈ ts ↔ t.length = ks.length ∧ ∀ x ∈ t, x ∈ vs) :
    p.member (.fcn g) (Val.set (ts.map fun t => .fcn (ks.zip t))).canon = .ok (funC g ks vs) := by
  have ck := inOrder_canon _ hko
  have cv := inOrder_canon _ hvo
  have cvs : ∀ y ∈ vs, Canon y := by cases cv with | set hc _ => exact hc
  have gk := (ground_set ks).1 hkg
  have gv := (ground_set vs).1 hvg
  have gg := (ground_fcn g).1 hgg
  have sK := shapeL_shaped hK
  have sV := shapeL_shaped hV
  have shf : ∀ h : List (Val × Val), (∀ q ∈ h, q.1 ∈ g.map Prod.fst ++ ks ∧ q.2 ∈ g.map Prod.snd ++ vs) →
      Shaped (.fcn kS (.all vS)) (.fcn h) := fun h hh => by
    unfold Shaped; exact fun q hq => ⟨sK _ (hh q hq).1, by simp only [Sh.at]; exact sV _ (hh q hq).2⟩
  have hY : ∀ Y ∈ sortBy Val.code ((ts.map fun t => Val.fcn (ks.zip t)).attach.map fun ⟨a, _⟩ => a.canon),
      ∃ t ∈ ts, Y = .fcn (ks.zip t) := by
    intro Y hY
    obtain ⟨⟨Z, hZ⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy _ hY)
    obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hZ
    exact ⟨t, htm, canon_idem _ (canon_zip ck fun y hy => cvs y (((ht t).1 htm).2 y hy))⟩
  rw [canon_set]
  simp only [Ctx.member]
  rw [anyOf_map_ok (g := fun Y => decide (Val.fcn g = Y)) fun Y hYm => by
    obtain ⟨t, htm, rfl⟩ := hY Y hYm
    have tv := ((ht t).1 htm).2
    exact hk (.fcn kS (.all vS)) _ _ hn
      (shf g fun q hq => ⟨List.mem_append_left _ (List.mem_map_of_mem hq),
        List.mem_append_left _ (List.mem_map_of_mem hq)⟩)
      (shf _ fun q hq => ⟨List.mem_append_right _ (List.of_mem_zip hq).1,
        List.mem_append_right _ (tv _ (List.of_mem_zip hq).2)⟩)
      (inOrder_canon _ hgo) (canon_zip ck fun y hy => cvs y (tv y hy))]
  congr 1
  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true, funC_iff gv (fun q hq => gg q hq) gk]
  constructor
  · rintro ⟨Y, hYm, hyy⟩
    obtain ⟨t, htm, rfl⟩ := hY Y hYm
    simp only [decide_eq_true_eq, Val.fcn.injEq] at hyy
    subst hyy
    have := (ht t).1 htm
    exact ⟨List.map_fst_zip (by omega),
      fun q hq => this.2 _ (List.of_mem_zip hq).2⟩
  · rintro ⟨hks, hvs⟩
    have htm : g.map Prod.snd ∈ ts := (ht _).2 ⟨by rw [← hks]; simp, fun y hy => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact hvs q hq⟩
    have hz : ks.zip (g.map Prod.snd) = g := by rw [← hks, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    obtain ⟨b, hb, hcode⟩ := sortBy_complete Val.code
      (List.mem_map.2 ⟨⟨_, List.mem_map.2 ⟨_, htm, rfl⟩⟩, List.mem_attach _ _, rfl⟩ :
        (Val.fcn (ks.zip (g.map Prod.snd))).canon ∈
          (ts.map fun t => Val.fcn (ks.zip t)).attach.map fun ⟨a, _⟩ => a.canon)
    rw [hz, canon_idem _ (inOrder_canon _ hgo)] at hcode
    obtain ⟨t, htm', rfl⟩ := hY b hb
    have gt : (Val.fcn (ks.zip t)).ground := (ground_fcn _).2 fun q hq =>
      ⟨gk _ (List.of_mem_zip hq).1, gv _ (((ht t).1 htm').2 _ (List.of_mem_zip hq).2)⟩
    exact ⟨_, hb, by simp [code_inj gt hgg hcode]⟩

namespace Ctx
variable (c : Ctx)

/-- `binder`, a quantifier over an enumerated set stopping at the member
that decides it, a set made through `mkSetF`. -/
def binderF (k : Nat) (σ : St) (ρ : Env) (b : Binder) (x : String) (S : Val) (body : Expr) : M Val :=
  match b, S with
  | .all, .set l => .bool <$> boolean ((! ·) <$>
      anyOfL (l.map fun v _ => (! ·) <$> (c.ev σ ((x, .val v) :: ρ) body >>= asBool)))
  | .ex, .set l => .bool <$> boolean (anyOfL (l.map fun v _ => c.ev σ ((x, .val v) :: ρ) body >>= asBool))
  | .filter, .set l => do
    c.mkSetF k (← l.filterM fun v => soft "a set whose members TLA⁺ leaves open" (c.ev σ ((x, .val v) :: ρ) body >>= asBool))
  | .map, S => do c.mkSetF k (← (← asSet S).mapM fun v => part (c.ev σ ((x, .val v) :: ρ) body))
  | _, _ => c.binder σ ρ b x S body

theorem binderF_eq {k} (h : c.EqShape k) : c.binderF k = c.binder := by
  funext σ ρ b x S body
  unfold binderF
  split
  · simp only [binder, allOf, anyOfL_map, List.map_map]; rfl
  · simp only [binder, anyOfL_map]
  · simp only [binder, c.mkSetF_eq h]
  · simp only [binder, c.mkSetF_eq h]
  · rfl

/-- `c.eq` answers `a = b` of two Booleans, numbers, strings or model
values as `==` does. -/
def EqAtoms : Prop := ∀ a b r, atomEq a b = some r → c.eq a b = .ok r

theorem anyAtom_eq {v : Val} {b : Bool} (h : c.EqAtoms) :
    ∀ {l}, anyAtom v l = some b → anyOf (l.map (c.eq v)) = .ok b
  | [], e => by cases e; rfl
  | u :: l, e => by
    unfold anyAtom at e
    split at e
    · next r => cases e; simp only [List.map, h _ _ _ r, anyOf]; rfl
    · next r => simp only [List.map, h _ _ _ r, anyOf]; exact anyAtom_eq h e
    · cases e

/-- `member`, `v` and each element of an enumerated set a value of one
kind of Booleans, numbers, strings or model values compared with `==`;
`atoms` says `c.eq` compares such values so. -/
def memberA (atoms : Bool) (k : Nat) (v : Val) : Val → M Bool
  | .set l => match atoms, anyAtom v l with
    | true, some b => .ok b
    | _, _ => c.memberS k v (.set l)
  | S => c.member v S

theorem memberA_eq {atoms : Bool} {k} (h : atoms = true → c.EqAtoms) (hs : c.EqShape k) :
    c.memberA atoms k = c.member := by
  funext v S
  cases S <;> simp only [memberA]
  next l =>
    split
    · next e => rw [member, anyAtom_eq c (h rfl) e]
    · rw [c.memberS_eq hs]

/-- `strictOps`, as a set: a name is found in it at once. -/
def strictSet : Std.HashSet String := .ofList strictOps

/-- The operators `predicate` makes a Boolean of, as a set. -/
def predicateSet : Std.HashSet String :=
  .ofList ["=", "#", "\\in", "\\notin", "\\subseteq", "~", "<=>", "/\\", "\\/", "=>"]

theorem predicate_set (o : String) (r : M Val) :
    (if predicateSet.contains o then boolean r else r) = predicate o r := by
  simp [predicateSet, predicate, Std.HashSet.contains_ofList]

/-- `strict`, its sets made through `mkSetF`. -/
def strictS (k : Nat) (o : String) (vs : List Val) : M Val :=
  match o, vs with
  | "{}", _ => c.mkSetF k vs
  | "UNION", [S] => do
    let members ← asSet S
    if !members.all Val.isSet then unknown "UNION of values whose elements TLA⁺ leaves open" else
    match members.mapM (fun m => match m with | .set l => some l | _ => none) with
    | some ls => c.mkSetF k ls.flatten
    | none => pure (.lazy (.union members))
  | "Cardinality", [.set l] => do
    let m ← c.distinctF k l
    let _ ← m.mapM fun u => c.eq u u
    pure (.int m.length)
  | "\\cup", [.set a, .set b] => c.mkSetF k (a ++ b)
  | "\\cap", [.set a, B] => do c.mkSetF k (← a.filterM (c.mem · B))
  | "\\", [.set a, B] => do
    if !B.isSet then unknown "\\ of a value whose elements TLA⁺ leaves open"
    else c.mkSetF k (← a.filterM fun v => (! ·) <$> c.mem v B)
  | _, _ => c.strict o vs

theorem strictS_eq {k} (h : c.EqShape k) : c.strictS k = c.strict := by
  funext o vs
  unfold strictS
  split <;> simp only [c.mkSetF_eq h, c.distinctF_eq h] <;> rfl

/-- `op.strictOp`, its operator found in `strictSet`. -/
def strictF (k : Nat) (σ : St) (ρ : Env) (o : String) (args : List Expr) : M Val :=
  if !strictSet.contains o then unknown s!"the operator {o}" else
  if predicateSet.contains o then boolean (go ()) else go ()
where
  go (_ : Unit) : M Val := do
    let vs ← args.mapM fun a => operand o (c.ev σ ρ a)
    c.strictS k o (← if o == "app" then pure vs else vs.mapM c.force)

theorem strictF_eq {k} (h : c.EqShape k) (σ : St) (ρ : Env) (o : String) (args : List Expr) :
    c.strictF k σ ρ o args = op.strictOp c σ ρ o args := by
  unfold strictF op.strictOp
  rw [predicate_set]
  simp [strictSet, Std.HashSet.contains_ofList, strictF.go, c.strictS_eq h]

end Ctx

/-- An operator of two arguments, `f` applying it as `strictS` does; and
whether `operand` takes a part of its operands, `predicate` makes a
Boolean of it and `strictF` forces its operands. -/
structure Bin where
  name : String
  part : Bool
  pred : Bool
  force : Bool
  f : Ctx → Nat → Val → Val → M Val
  hf : ∀ c k A B, f c k A B = c.strictS k name [A, B] := by intros; rfl
  hs : name ∈ Ctx.strictOps := by decide
  hpart : ["{}", "<<>>", "Append"].contains name = part := by decide
  hpred : ["=", "#", "\\in", "\\notin", "\\subseteq", "~", "<=>", "/\\", "\\/", "=>"].contains name = pred := by decide
  hforce : (name == "app") = !force := by decide

/-- The operators of Integers, sets and sequences most evaluated. -/
def bins : List Bin := [
  { name := "+", part := false, pred := false, force := true, f := fun _ _ A B => do pure (.int ((← asInt A) + (← asInt B))) },
  { name := "-", part := false, pred := false, force := true, f := fun _ _ A B => do pure (.int ((← asInt A) - (← asInt B))) },
  { name := "*", part := false, pred := false, force := true, f := fun _ _ A B => do pure (.int ((← asInt A) * (← asInt B))) },
  { name := "%", part := false, pred := false, force := true, f := fun _ _ A B => do
      let a ← asInt A; let b ← asInt B
      if b > 0 then pure (.int (a % b)) else undef "% by a number that is not positive" },
  { name := "<", part := false, pred := false, force := true, f := fun _ _ A B => do pure (.bool ((← asInt A) < (← asInt B))) },
  { name := ">", part := false, pred := false, force := true, f := fun _ _ A B => do pure (.bool ((← asInt A) > (← asInt B))) },
  { name := "<=", part := false, pred := false, force := true, f := fun _ _ A B => do pure (.bool ((← asInt A) ≤ (← asInt B))) },
  { name := ">=", part := false, pred := false, force := true, f := fun _ _ A B => do pure (.bool ((← asInt A) ≥ (← asInt B))) },
  { name := "..", part := false, pred := false, force := true, f := fun _ _ A B => do
      let a ← asInt A; let b ← asInt B
      if b - a ≥ limit then unknown "a range too large to enumerate"
      else pure (.set ((List.range (b - a + 1).toNat).map fun (i : Nat) => .int (a + i))) },
  { name := "\\in", part := false, pred := true, force := true, f := fun c _ A B => .bool <$> c.mem A B },
  { name := "\\notin", part := false, pred := true, force := true, f := fun c _ A B => .bool <$> (! ·) <$> c.mem A B },
  { name := "\\subseteq", part := false, pred := true, force := true, f := fun c _ A B => .bool <$> c.subseteq A B },
  { name := "Append", part := true, pred := false, force := true, f := fun _ _ A B => do pure (tuple ((← Ctx.seqArg A) ++ [B])) },
  { name := ":>", part := false, pred := false, force := true, f := fun _ _ A B => pure (.fcn [(A, B)]) },
  { name := "app", part := false, pred := false, force := false, f := fun c _ A B => c.app A B },
  { name := "->", part := false, pred := false, force := true, f := fun c _ A B => c.funSet A B }]

/-- `bins` by name. -/
def binTable : Std.HashMap String Bin := .ofList (bins.map fun b => (b.name, b))

/-- The operator of `bins` named `o`, if there is one: its name checked,
so that nothing of the table needs proof. -/
def bin (o : String) : Option Bin :=
  match binTable[o]? with
  | some b => if b.name == o then some b else none
  | none => none

theorem bin_name {o b} (h : bin o = some b) : b.name = o := by
  unfold bin at h
  split at h
  · split at h
    · cases h; simp_all
    · cases h
  · cases h

namespace Ctx
variable (c : Ctx)

/-- `opB` of an operator of `bins`: `strictF`, as it is of one. -/
def binOp (k : Nat) (σ : St) (ρ : Env) (b : Bin) (a v : Expr) : M Val :=
  let go (_ : Unit) : M Val := do
    let x ← openBool (if b.part then part (c.ev σ ρ a) else c.ev σ ρ a)
    let y ← openBool (if b.part then part (c.ev σ ρ v) else c.ev σ ρ v)
    if b.force then b.f c k (← c.force x) (← c.force y) else b.f c k x y
  if b.pred then boolean (go ()) else go ()

theorem binOp_eq {k} (σ : St) (ρ : Env) (b : Bin) (a v : Expr) :
    c.binOp k σ ρ b a v = c.strictF k σ ρ b.name [a, v] := by
  have hs : strictSet.contains b.name = true := by
    simpa [strictSet, Std.HashSet.contains_ofList] using b.hs
  have hp : predicateSet.contains b.name = b.pred := by
    rw [← b.hpred]; simp [predicateSet, Std.HashSet.contains_ofList]
  have hop : ∀ r, operand b.name r = openBool (if b.part then part r else r) := by
    intro r; unfold operand; rw [b.hpart]
  unfold binOp strictF strictF.go
  rw [b.hforce]
  cases b.force <;>
  simp only [hs, hp, hop, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.mapM_cons,
    List.mapM_nil, bind_assoc, pure_bind, ← b.hf]

/-- `strictF` of two arguments, an operator of `bins` found at once. -/
def binF (k : Nat) (σ : St) (ρ : Env) (o : String) (a v : Expr) : M Val :=
  match bin o with
  | some b => c.binOp k σ ρ b a v
  | none => c.strictF k σ ρ o [a, v]

theorem binF_eq {k} (σ : St) (ρ : Env) (o : String) (a v : Expr) :
    c.binF k σ ρ o a v = c.strictF k σ ρ o [a, v] := by
  unfold binF
  split
  · next b hb => rw [binOp_eq, bin_name hb]
  · rfl

/-- `op` of an operator no definition names: a connective's second side,
`[A]_v`'s action and `ENABLED`'s states run only where needed, and an
operator of two arguments of `bins` found at once (`binF`). -/
def opB (k : Nat) (σ : St) (ρ : Env) (o : String) (args : List Expr) : M Val :=
  match args with
  | [p, a, b] => if o == "IF" then do c.ev σ ρ (if ← guard (c.ev σ ρ p) then a else b)
                 else if o == "$in" then c.ev σ ρ p
                 else c.strictF k σ ρ o args
  | [e] => match o with
    | "'" => if σ.primed then undef "a primed expression primed again"
             else c.ev (.mk σ.cur σ.nxt true) ρ e
    | "UNCHANGED" => do .bool <$> c.unchanged σ ρ e
    | "ENABLED" => if σ.primed then c.whole σ "ENABLED primed where the next state is not complete yet" fun σ =>
        match σ.nxt with
        | some t => c.ev (.mk t none false) ρ (.op "ENABLED" [e])
        | none => undef "ENABLED primed where there is no next state"
      else
      let any : M Val := match c.w.enabled with
        | some f => .bool <$> f σ.cur ρ e
        | none => unknown "ENABLED without a universe of states"
      match c.w.states with
      | some ts => if e.marked then any else do
        if ← anyOfL (ts.map fun t _ => c.ev (.mk σ.cur (some t) false) ρ e >>= asBool) then pure (.bool true) else any
      | none => any
    | "[]" | "<>" => unknown "a temporal formula where a value is needed"
    | _ => c.strictF k σ ρ o args
  | [a, v] => match o with
    | "=" | "#" => if a.same v then pure (.bool (o == "=")) else
      predicate o <| bothOpen (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ v)) fun x y => do
        c.strict o (← [x, y].mapM c.force)
    | "[A]_" => match c.unchanged σ ρ v with
      | .ok true => .ok (.bool true)
      | u => .bool <$> connective "\\/" (c.ev σ ρ a >>= asBool) u
    | "<<A>>_" => .bool <$>
      connectiveL "/\\" (c.ev σ ρ a >>= asBool) fun _ => (! ·) <$> c.unchanged σ ρ v
    | "\\cdot" => c.cdot σ ρ a v
    | "~>" | "WF_" | "SF_" => unknown "a temporal formula where a value is needed"
    | "/\\" | "\\/" | "=>" => .bool <$>
      connectiveL o (c.ev σ ρ a >>= asBool) fun _ => c.ev σ ρ v >>= asBool
    | _ => c.binF k σ ρ o a v
  | _ => c.strictF k σ ρ o args

theorem opB_eq {k} (h : c.EqShape k) {σ : St} {ρ : Env} {o : String} {args : List Expr} (hl : c.lookup ρ o = none) :
    c.opB k σ ρ o args = c.op σ ρ o args := by
  rcases args with _ | ⟨p, _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩
  · simp only [opB, op, hl, c.strictF_eq h]
  · unfold opB
    dsimp only
    split
    case h_3 =>
      simp only [op, hl]
      split
      · rfl
      · cases c.w.states with
        | none => rfl
        | some ts => simp only [anyOfL_map]; try rfl
    case h_6 =>
      unfold op
      simp only [hl]
      exact c.strictF_eq h σ ρ o _
    all_goals simp only [op, hl]
  · unfold opB
    dsimp only
    split
    case h_3 =>
      simp only [op, hl]
      rcases c.unchanged σ ρ a with e | _ | _ <;> try rfl
      rcases c.ev σ ρ p >>= asBool with e | _ | _ <;> rfl
    case h_12 =>
      unfold op
      simp only [hl]
      rw [binF_eq]
      exact c.strictF_eq h σ ρ o _
    all_goals simp only [op, hl, connectiveL_eq]
  · simp only [opB, op, hl, c.strictF_eq h]
  · simp only [opB, op, hl, c.strictF_eq h]

/-- `lookup`, the world's definitions read from `t`. -/
def lookupT (t : Std.HashMap String Def) (ρ : Env) (x : String) : Option Def := ρ.lookup x <|> t[x]?

/-- `t` gives each name the world's first definition of it. -/
def Table (t : Std.HashMap String Def) : Prop := ∀ x, t[x]? = c.w.defs.lookup x

theorem lookupT_eq {t} (ht : c.Table t) (ρ : Env) (x : String) : lookupT t ρ x = c.lookup ρ x := by
  simp [lookupT, lookup, ht x]

/-- `arg`, through `t`. -/
def argT (t : Std.HashMap String Def) (ρ : Env) : Expr → Def
  | .lambda ps e => .op ps e ρ
  | e@(.name g) => match lookupT t ρ g with
    | some d@(.op (_ :: _) _ _) => d
    | _ => .expr e ρ
  | e => .expr e ρ

theorem argT_eq {t} (ht : c.Table t) (ρ : Env) : argT t ρ = c.arg ρ := by
  funext e
  cases e <;> (simp only [argT, lookupT_eq c ht]; try rfl)

/-- `p` is the context `c` evaluates its operands in: `c.ev` is `p.eval`'s,
in order, and `c.mem` `p.member`, which compares deep enough below `k`. -/
def Below (p : Ctx) (k : Nat) : Prop :=
  (∀ σ ρ e, c.ev σ ρ e = Val.canon <$> p.eval σ ρ e) ∧ p.w = c.w ∧ c.mem = p.member ∧ p.EqShape (k - 1)

/-- `v \in SUBSET S` and `v \notin SUBSET S`, `p` the context `c`
evaluates in: of a set `S` of up to 16 elements, both in order, of one
shape, `v` a sublist of `S`, without the subsets of `S`. -/
def subsetIn (p : Ctx) (k : Nat) (σ : St) (ρ : Env) (o : String) (a T : Expr) : M Val :=
  let X : M Val := do p.force (← operand "SUBSET" (p.ev σ ρ T))
  let slow (A : Val) : M Val := do
    let B ← operand o (canonFast <$> (X >>= p.strict1 "SUBSET"))
    c.strictS k o (← [A, B].mapM c.force)
  boolean do
    let A ← operand o (c.ev σ ρ a)
    match X with
    | .ok (.set l) =>
      if l.length ≤ 16 && (Val.set l).inOrder && (Val.set l).ground then
        match ← c.force A with
        | .set xs => match shapeL (xs ++ l) with
          | some e => if e.need + 3 < k && (Val.set xs).inOrder && (Val.set xs).ground then
                        pure (.bool (if o == "\\notin" then !sublC xs l else sublC xs l))
                      else slow A
          | none => slow A
        | _ => slow A
      else slow A
    | _ => slow A

theorem ev_subset {p : Ctx} {k : Nat} (hp : c.Below p k) {σ : St} {ρ : Env} {T : Expr}
    (hS : c.lookup ρ "SUBSET" = none) :
    c.ev σ ρ (.op "SUBSET" [T]) =
      Val.canon <$> ((do p.force (← operand "SUBSET" (p.ev σ ρ T))) >>= p.strict1 "SUBSET") := by
  have hS' : p.lookup ρ "SUBSET" = none := by simpa [lookup, hp.2.1] using hS
  rw [hp.1]
  show Val.canon <$> p.op σ ρ "SUBSET" [T] = _
  have hc : strictOps.contains "SUBSET" = true := by decide
  have hpr : ∀ r, predicate "SUBSET" r = r := fun r => by unfold predicate; rw [if_neg (by decide)]
  simp only [op, hS', op.strictOp, hc, hpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mapM_cons,
    List.mapM_nil, bind_assoc, pure_bind]
  rfl

theorem subsetIn_eq {p : Ctx} {k : Nat} (hp : c.Below p k) (h : c.EqShape k) {σ : St} {ρ : Env} {o : String}
    {a T : Expr} (ho : o = "\\in" ∨ o = "\\notin") (hS : c.lookup ρ "SUBSET" = none) :
    c.subsetIn p k σ ρ o a T = op.strictOp c σ ρ o [a, .op "SUBSET" [T]] := by
  have hc : strictOps.contains o = true := by rcases ho with rfl | rfl <;> decide
  have hpr : ∀ r, predicate o r = boolean r := fun r => by
    unfold predicate; rw [if_pos (by rcases ho with rfl | rfl <;> decide)]
  have happ : (o == "app") = false := by rcases ho with rfl | rfl <;> decide
  simp only [op.strictOp, hc, hpr, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mapM_cons,
    List.mapM_nil, bind_assoc, pure_bind, ev_subset c hp hS]
  unfold subsetIn
  simp only [c.strictS_eq h, canonFast_eq, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  congr 1
  rcases operand o (c.ev σ ρ a) with err | A
  · rfl
  generalize operand "SUBSET" (p.ev σ ρ T) = Y
  rcases Y with err | y
  · rfl
  simp only [bind, Except.bind, pure, Except.pure]
  generalize p.force y = Z
  rcases Z with err | S
  · rfl
  dsimp only
  split
  · next l hl =>
    obtain rfl : S = .set l := by injection hl
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨h16, hlo⟩, hlg⟩ := hcond
      have hs1 : p.strict1 "SUBSET" (.set l) = .ok (.set (subsets l)) := by
        show (if l.length > 16 then (pure (.lazy (.subset (.set l))) : M Val) else pure (.set (subsets l))) = _
        rw [if_neg (by omega)]; rfl
      have hB : c.force (Val.set (subsets l)).canon = .ok (Val.set (subsets l)).canon := by
        rw [canon_set]; rfl
      simp only [hs1, Functor.map, Except.map, operand_ok, hB]
      rcases c.force A with err | A'
      · rfl
      dsimp only
      split
      · next xs =>
        split
        · next e he =>
          split
          · next hc2 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
            obtain ⟨⟨hn, hxo⟩, hxg⟩ := hc2
            have hm := member_subsets hp.2.2.2 hlo hlg hxo hxg he (by omega)
            rcases ho with rfl | rfl
            · show _ = Val.bool <$> c.mem _ _
              rw [hp.2.2.1, hm]; rfl
            · show _ = Val.bool <$> (! ·) <$> c.mem _ _
              rw [hp.2.2.1, hm]; rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

/-- The sets `[S -> T]` takes, each forced, in the order `strictOp` takes them. -/
def funArgs (p : Ctx) (σ : St) (ρ : Env) (S T : Expr) : M (Val × Val) := do
  let x ← operand "->" (p.ev σ ρ S)
  let y ← operand "->" (p.ev σ ρ T)
  let x ← p.force x
  let y ← p.force y
  pure (x, y)

/-- `v \in [S -> T]` and `v \notin [S -> T]`, `p` the context `c`
evaluates in: of sets `S` and `T` in order of at most `limit` functions,
`v` a function in order of one shape with them, its keys `S` and its
values in `T` (`funC`), without the functions. -/
def funIn (p : Ctx) (k : Nat) (σ : St) (ρ : Env) (o : String) (a S T : Expr) : M Val :=
  let slow (A : Val) : M Val := do
    let B ← operand o (canonFast <$> (funArgs p σ ρ S T >>= fun xy => p.strict2 "->" xy.1 xy.2))
    c.strictS k o (← [A, B].mapM c.force)
  boolean do
    let A ← operand o (c.ev σ ρ a)
    match funArgs p σ ρ S T with
    | .ok (.set ks, .set vs) => match shapeL ks with
      | some kK =>
        if kK.need + 1 < k && !ks.isEmpty && !vs.isEmpty && (Val.set ks).inOrder then
          -- more than `limit` functions: kept unevaluated, as `funSet` keeps them
          if limit < vs.length ^ ks.length then
            c.strictS k o (← [A, .lazy (.funSet (.set ks) (.set vs))].mapM c.force)
          else if (Val.set vs).inOrder && (Val.set vs).ground then
            match ← c.force A with
            | .fcn g => match shapeL (g.map Prod.fst ++ ks), shapeL (g.map Prod.snd ++ vs) with
              | some kS, some vS =>
                if (Sh.fcn kS (.all vS)).need + 1 < k && (Val.fcn g).inOrder && (Val.fcn g).ground then
                  pure (.bool (if o == "\\notin" then !funC g ks vs else funC g ks vs))
                else slow A
              | _, _ => slow A
            | _ => slow A
          else slow A
        else slow A
      | none => slow A
    | _ => slow A

theorem ev_funset {p : Ctx} {k : Nat} (hp : c.Below p k) {σ : St} {ρ : Env} {S T : Expr}
    (hS : c.lookup ρ "->" = none) :
    c.ev σ ρ (.op "->" [S, T]) = Val.canon <$> (funArgs p σ ρ S T >>= fun xy => p.strict2 "->" xy.1 xy.2) := by
  have hS' : p.lookup ρ "->" = none := by simpa [lookup, hp.2.1] using hS
  rw [hp.1]
  show Val.canon <$> p.op σ ρ "->" [S, T] = _
  have hc : strictOps.contains "->" = true := by decide
  have hpr : ∀ r, predicate "->" r = r := fun r => by unfold predicate; rw [if_neg (by decide)]
  simp only [op, hS', op.strictOp, hc, hpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mapM_cons,
    List.mapM_nil, bind_assoc, pure_bind, funArgs]
  rfl

/-- A set in order of one shape compared deep enough is its own distinct values. -/
theorem distinct_inOrder {p : Ctx} {k : Nat} (hk : p.EqShape k) {ks : List Val} {kS : Sh}
    (hko : (Val.set ks).inOrder = true) (hkS : ∀ x ∈ ks, Shaped kS x) (hn : kS.need < k) :
    p.distinct ks = .ok ks := by
  apply distinct_apart
  cases inOrder_canon _ hko with
  | set hc hs =>
    refine hs.imp_of_mem fun {a b} ha hb r => ?_
    have ga := (hkS a ha).ground
    have ne : b ≠ a := fun e => by
      subst e
      exact absurd (r.2 rfl ▸ code_lt_six ga) (List.lt_irrefl _)
    rw [hk kS b a hn (hkS b hb) (hkS a ha) (hc b hb) (hc a ha)]
    simp [ne]

theorem map_const_replicate (vs : List Val) : ∀ l : List Val, l.map (fun _ => vs) = List.replicate l.length vs
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, map_const_replicate vs l, List.length_cons, List.replicate_succ]

/-- `[ks -> vs]` of sets in order, as `funSet` makes it: its functions. -/
theorem funSet_funs {p : Ctx} {k : Nat} (hk : p.EqShape k) {ks vs : List Val} {kS : Sh}
    (hne : ks ≠ []) (hve : vs ≠ []) (hl : vs.length ^ ks.length ≤ limit)
    (hko : (Val.set ks).inOrder = true) (hkS : ∀ x ∈ ks, Shaped kS x) (hn : kS.need < k) :
    ∃ ts : List (List Val), p.strict2 "->" (.set ks) (.set vs) = .ok (.set (ts.map fun t => .fcn (ks.zip t))) ∧
      ∀ t, t ∈ ts ↔ t.length = ks.length ∧ ∀ x ∈ t, x ∈ vs := by
  obtain ⟨ts, ht, -, hm⟩ := tuples_replicate ks.length hl
  refine ⟨ts, ?_, hm⟩
  have hd := distinct_inOrder hk hko hkS hn
  have hr := map_const_replicate vs
  obtain ⟨k0, ks', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨v0, vs', rfl⟩ := List.exists_cons_of_ne_nil hve
  show p.funSet _ _ = _
  unfold funSet
  simp only [Val.isSet, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hd, bind, Except.bind]
  rw [hr, ht]
  rfl

/-- `[ks -> vs]` of more than `limit` functions, as `funSet` keeps it: unevaluated. -/
theorem funSet_lazy {p : Ctx} {k : Nat} (hk : p.EqShape k) {ks vs : List Val} {kS : Sh}
    (hne : ks ≠ []) (hve : vs ≠ []) (hl : limit < vs.length ^ ks.length)
    (hko : (Val.set ks).inOrder = true) (hkS : ∀ x ∈ ks, Shaped kS x) (hn : kS.need < k) :
    p.strict2 "->" (.set ks) (.set vs) = .ok (.lazy (.funSet (.set ks) (.set vs))) := by
  have hd := distinct_inOrder hk hko hkS hn
  have ht := tuples_replicate_none ks.length hl
  obtain ⟨k0, ks', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨v0, vs', rfl⟩ := List.exists_cons_of_ne_nil hve
  show p.funSet _ _ = _
  unfold funSet
  simp only [Val.isSet, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hd, bind, Except.bind]
  rw [map_const_replicate, ht]
  rfl

theorem funIn_eq {p : Ctx} {k : Nat} (hp : c.Below p k) (h : c.EqShape k) {σ : St} {ρ : Env} {o : String}
    {a S T : Expr} (ho : o = "\\in" ∨ o = "\\notin") (hS : c.lookup ρ "->" = none) :
    c.funIn p k σ ρ o a S T = op.strictOp c σ ρ o [a, .op "->" [S, T]] := by
  have hc : strictOps.contains o = true := by rcases ho with rfl | rfl <;> decide
  have hpr : ∀ r, predicate o r = boolean r := fun r => by
    unfold predicate; rw [if_pos (by rcases ho with rfl | rfl <;> decide)]
  have happ : (o == "app") = false := by rcases ho with rfl | rfl <;> decide
  simp only [op.strictOp, hc, hpr, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mapM_cons,
    List.mapM_nil, bind_assoc, pure_bind, ev_funset c hp hS]
  unfold funIn
  simp only [c.strictS_eq h, canonFast_eq, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  congr 1
  rcases operand o (c.ev σ ρ a) with err | A
  · rfl
  simp only [bind, Except.bind, pure, Except.pure]
  generalize funArgs p σ ρ S T = XY
  rcases XY with err | ⟨x, y⟩
  · rfl
  dsimp only
  split
  · next ks vs hxy =>
    obtain ⟨rfl, rfl⟩ : x = .set ks ∧ y = .set vs := by injection hxy with e; injection e; exact ⟨‹_›, ‹_›⟩
    split
    · next kK hkK =>
      split
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
        obtain ⟨⟨⟨hn0, hke⟩, hve⟩, hko⟩ := hcond
        split
        · next hl =>
          have hcl : Val.canon (.lazy (.funSet (.set ks) (.set vs))) = .lazy (.funSet (.set ks) (.set vs)) :=
            canon_idem _ (.lazy _)
          rw [funSet_lazy hp.2.2.2 hke hve hl hko (shapeL_shaped hkK) (by omega)]
          simp only [Functor.map, Except.map, hcl, operand_ok]
          all_goals (rcases c.force A with err | A' <;> rfl)
        rename_i hnl
        split
        case isFalse => rfl
        rename_i hcv
        simp only [Bool.and_eq_true] at hcv
        obtain ⟨hvo, hvg⟩ := hcv
        have hl : vs.length ^ ks.length ≤ limit := by omega
        have hkg : (Val.set ks).ground = true := (ground_set ks).2 fun x hx => (shapeL_shaped hkK x hx).ground
        obtain ⟨ts, hts, hm⟩ := funSet_funs hp.2.2.2 hke hve hl hko (shapeL_shaped hkK) (by omega)
        have hB : c.force (Val.set (ts.map fun t => .fcn (ks.zip t))).canon =
            .ok (Val.set (ts.map fun t => .fcn (ks.zip t))).canon := by
          rw [canon_set]; rfl
        simp only [hts, Functor.map, Except.map, operand_ok, hB]
        rcases c.force A with err | A'
        · rfl
        dsimp only
        split
        · next g =>
          split
          · next kS vS hK hV =>
            split
            · next hc2 =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
              obtain ⟨⟨hn, hgo⟩, hgg⟩ := hc2
              have hmem := member_funs hp.2.2.2 hko hkg hvo hvg hgo hgg hK hV (by omega) hm
              rcases ho with rfl | rfl
              · show _ = Val.bool <$> c.mem _ _
                rw [hp.2.2.1, hmem]; rfl
              · show _ = Val.bool <$> (! ·) <$> c.mem _ _
                rw [hp.2.2.1, hmem]; rfl
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

/-- `op`, its operator looked up once, in `t`; `v \in SUBSET S` through
`subsetIn`, `p` the context `c` evaluates in, if there is one. -/
def opT (t : Std.HashMap String Def) (k : Nat) (p : Option Ctx) (σ : St) (ρ : Env) (o : String)
    (args : List Expr) : M Val :=
  match lookupT t ρ o with
  | some (.op ps body ρ') =>
    if ps.length != args.length then undef s!"{o} applied to {args.length} arguments"
    else c.ev σ (ps.zip (args.map (argT t ρ)) ++ ρ') body
  | some _ => undef s!"{o} applied to arguments, though it takes none"
  | none => match p, args with
    | some q, [a, .op "SUBSET" [T]] =>
      if (o == "\\in" || o == "\\notin") && (lookupT t ρ "SUBSET").isNone then c.subsetIn q k σ ρ o a T
      else c.opB k σ ρ o args
    | some q, [a, .op "->" [S, T]] =>
      if (o == "\\in" || o == "\\notin") && (lookupT t ρ "->").isNone then c.funIn q k σ ρ o a S T
      else c.opB k σ ρ o args
    | _, _ => c.opB k σ ρ o args

theorem opT_eq {t k p} (ht : c.Table t) (h : c.EqShape k) (hp : ∀ q, p = some q → c.Below q k) :
    c.opT t k p = c.op := by
  funext σ ρ o args
  unfold opT
  rw [lookupT_eq c ht, argT_eq c ht]
  cases hl : c.lookup ρ o with
  | none =>
    dsimp only
    split
    · next q a T =>
      split
      · next hc =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
          lookupT_eq c ht] at hc
        rw [c.subsetIn_eq (hp q rfl) h hc.1 hc.2]
        rcases hc.1 with rfl | rfl <;> (simp only [op, hl]; rfl)
      · exact opB_eq c h hl
    · next q a S T =>
      split
      · next hc =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
          lookupT_eq c ht] at hc
        rw [c.funIn_eq (hp q rfl) h hc.1 hc.2]
        rcases hc.1 with rfl | rfl <;> (simp only [op, hl]; rfl)
      · exact opB_eq c h hl
    · exact opB_eq c h hl
  | some d => cases d <;> simp [op, hl]

/-- The value of the name `x` of the definition `d`, if any. -/
def defT (σ : St) (x : String) : Option Def → M Val
  | some (.val v) => pure v
  | some (.expr d ρ') => c.ev σ ρ' d
  | some (.op [] d ρ') => c.ev σ ρ' d
  | some (.op ..) => undef s!"the operator {x} without its arguments"
  | none => if c.w.vars.contains x then var σ x else constant x

/-- `ns` gives each name the world's first definition of it, and a value
it may give, that definition's in every state. -/
def Names (ns : Std.HashMap String (Def × Option Val)) : Prop :=
  ∀ x, (ns[x]?).map Prod.fst = c.w.defs.lookup x ∧
    ∀ d v, ns[x]? = some (d, some v) → ∀ σ, c.defT σ x (some d) = .ok v

/-- `eval`, through `opT` and `binderF`, the world's names read from
`ns`. -/
def evalT (t : Std.HashMap String Def) (ns : Std.HashMap String (Def × Option Val)) (k : Nat) (p : Option Ctx)
    (σ : St) (ρ : Env) : Expr → M Val
  | .name x => match ρ.lookup x with
    | some d => c.defT σ x (some d)
    | none => match ns[x]? with
      | some (_, some v) => pure v
      | some (d, none) => c.defT σ x (some d)
      | none => c.defT σ x none
  | .op o args => c.opT t k p σ ρ o args
  | .bind b x s body => match c.unbind ρ b x s body with
    | some e => c.ev σ ρ e
    | none => do c.binderF k σ ρ b x (← c.ev σ ρ s >>= c.force) body
  | e => c.eval σ ρ e

theorem evalT_eq {t ns k p} (ht : c.Table t) (hn : c.Names ns) (h : c.EqShape k)
    (hp : ∀ q, p = some q → c.Below q k) : c.evalT t ns k p = c.eval := by
  funext σ ρ e
  cases e
  case name x =>
    have he : c.eval σ ρ (.name x) = c.defT σ x (ρ.lookup x <|> c.w.defs.lookup x) := rfl
    rw [he]
    simp only [evalT]
    split
    · next d hρ => rw [hρ]; rfl
    · next hρ =>
      rw [hρ]
      change _ = c.defT σ x (c.w.defs.lookup x)
      rw [← (hn x).1]
      split
      · next d v hv => rw [hv]; exact ((hn x).2 d v hv σ).symm
      · next d hv => rw [hv]; rfl
      · next hv => rw [hv]; rfl
  all_goals first
    | rfl
    | (simp [evalT, eval, opT_eq c ht h hp, binderF_eq c h] <;> rfl)

end Ctx

/-- A list of names as a table, each name to its first. -/
def table {β} (defs : List (String × β)) : Std.HashMap String β :=
  defs.foldl (fun t p => t.insertIfNew p.1 p.2) ∅

theorem table_get {β} (defs : List (String × β)) (x : String) : (table defs)[x]? = defs.lookup x := by
  suffices ∀ (t : Std.HashMap String β), (defs.foldl (fun t p => t.insertIfNew p.1 p.2) t)[x]? =
      (t[x]? <|> defs.lookup x) by simpa [table] using this ∅
  induction defs with
  | nil => simp
  | cons p defs ih =>
    intro t
    obtain ⟨y, d⟩ := p
    simp only [List.foldl, ih, Std.HashMap.getElem?_insertIfNew, List.lookup]
    by_cases h : y = x
    · subst h
      cases ht : t[y]? with
      | none =>
        have hm : ¬ y ∈ t := by rw [Std.HashMap.mem_iff_isSome_getElem?, ht]; simp
        simp [hm, ht]
      | some v =>
        have hm : y ∈ t := by rw [Std.HashMap.mem_iff_isSome_getElem?, ht]; rfl
        simp [hm, ht]
    · have h1 : (y == x) = false := beq_false_of_ne h
      have h2 : (x == y) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2]

theorem lookup_map {β γ} (f : String × β → γ) (x : String) :
    ∀ l : List (String × β), (l.map fun p => (p.1, f p)).lookup x = (l.lookup x).map fun b => f (x, b)
  | [] => rfl
  | (y, b) :: l => by
    simp only [List.map_cons, List.lookup]
    cases h : x == y
    · exact lookup_map f x l
    · rw [beq_iff_eq.1 h]; rfl

/-- The context `tie` has at depth 0. -/
def tie0 (O : Oracle) (w : World) : Ctx :=
  let deep {α} : M α := unknown "an expression nested too deep"
  { O, w, ev := fun _ _ _ => deep, mem := fun _ _ => deep, eq := fun _ _ => deep, app := fun _ _ => deep }

/-- The value `cs` keeps for `e`, where no name is bound. -/
def cached (cs : List (Expr × Val)) (ρ : Env) (e : Expr) : Option Val :=
  if ρ.isEmpty then (cs.find? (·.1.same e)).map (·.2) else none

/-- A set a model's context may keep: of records, or a product. (`v \in
[S -> T]` and `v \in SUBSET S` need no set: `funIn`, `subsetIn`.) -/
def Expr.kept : Expr → Bool
  | .recordSet _ | .op "\\X" _ => true
  | _ => false

/-- `f`, the values `cs` keeps for sets `Expr.kept` read first. -/
def readKept (cs : List (Expr × Val)) (f : St → Env → Expr → M Val) (σ : St) (ρ : Env) (e : Expr) : M Val :=
  if e.kept then match cached cs ρ e with
    | some v => pure v
    | none => f σ ρ e
  else f σ ρ e

/-- An evaluation as a value: a function returning one is called once,
not on each evaluation as a function of three more arguments is. -/
structure EvFn where
  ev : St → Env → Expr → M Val

/-- `f`, reading the values `cs` keeps where it has any: `f` itself where
it has none. -/
@[noinline] def keepEv (cs : List (Expr × Val)) (f : St → Env → Expr → M Val) : EvFn :=
  if cs.isEmpty then ⟨f⟩ else ⟨readKept cs f⟩

/-- An evaluation that reads the values `cs` keeps is the evaluation, where
each is its value. -/
theorem cached_ev {cs : List (Expr × Val)} {f : St → Env → Expr → M Val}
    (h : ∀ e v, (e, v) ∈ cs → ∀ σ, f σ [] e = .ok v) : (keepEv cs f).ev = f := by
  unfold keepEv
  split
  · rfl
  funext σ ρ e
  show readKept cs f σ ρ e = f σ ρ e
  unfold readKept
  split
  case isFalse => rfl
  unfold cached
  split
  · next v hv =>
    split at hv
    · next hc =>
      obtain ⟨⟨e', v'⟩, hf, he⟩ := Option.map_eq_some_iff.1 hv
      cases he
      have hs := List.find?_some hf
      simp only at hs
      cases Expr.eq_of_same _ hs
      have hρ : ρ = [] := List.isEmpty_iff.1 hc
      subst hρ
      exact (h _ _ (List.mem_of_find?_eq_some hf) σ).symm
    · cases hv
  · rfl

namespace Ctx
variable (c : Ctx)

/-- `evalT`, in order (`canonFast`): but the value `ns` gives a name is
in order already, so not looked over again, as a large set of constant
level would be in each state. -/
def evalC (t : Std.HashMap String Def) (ns : Std.HashMap String (Def × Option Val)) (k : Nat) (p : Option Ctx)
    (σ : St) (ρ : Env) : Expr → M Val
  | .name x => match ρ.lookup x with
    | some d => canonFast <$> c.defT σ x (some d)
    | none => match ns[x]? with
      | some (_, some v) => pure v
      | some (d, none) => canonFast <$> c.defT σ x (some d)
      | none => canonFast <$> c.defT σ x none
  | e => canonFast <$> c.evalT t ns k p σ ρ e

theorem evalC_eq {t ns k p} (ht : c.Table t) (hn : c.Names ns) (h : c.EqShape k)
    (hp : ∀ q, p = some q → c.Below q k)
    (hcn : ∀ (x : String) (d : Def) (v : Val), ns[x]? = some (d, some v) → v.canon = v) :
    c.evalC t ns k p = fun σ ρ e => Val.canon <$> c.eval σ ρ e := by
  funext σ ρ e
  rw [← c.evalT_eq ht hn h hp]
  cases e
  case name x =>
    simp only [evalC, evalT, canonFast_eq]
    split
    · rfl
    · split
      · next d v hv => simp only [Functor.map, Except.map, pure, Except.pure, hcn x d v hv]
      · rfl
      · rfl
  all_goals simp only [evalC, canonFast_eq]

end Ctx

/-- The context of depth `n + 1` over `c`, of depth `n`, and the context
below `c`, evaluating through `evalT` with the world's definitions in `t`
and its names in `ns`, and the sets `cs` keeps (`cached`) read. -/
def stepT (O : Oracle) (w : World) (t : Std.HashMap String Def) (ns : Std.HashMap String (Def × Option Val))
    (cs : List (Expr × Val)) (n : Nat) (cp : Ctx × Option Ctx) : Ctx × Option Ctx :=
  let (c, p) := cp
  ({ O, w, ev := (keepEv cs (c.evalC t ns n p)).ev,
     mem := c.memberA (n != 0) n, eq := c.equal, app := c.apply }, some c)

/-- The contexts `k` levels above `cp`, of depth `b`. -/
def tieUp (O : Oracle) (w : World) (t : Std.HashMap String Def) (ns : Std.HashMap String (Def × Option Val))
    (cs : List (Expr × Val)) (b : Nat) (cp : Ctx × Option Ctx) : Nat → Ctx × Option Ctx
  | 0 => cp
  | k + 1 => stepT O w t ns cs (b + k) (tieUp O w t ns cs b cp k)

/-- `tie` at depth `n` and the context below it. -/
def tieBelow (O : Oracle) (w : World) (n : Nat) : Ctx × Option Ctx :=
  (tie O w n, match n with | 0 => none | m + 1 => some (tie O w m))

/-- Contexts built above `tie`'s, its names in `ns` and the sets `cs`
keeps, at every depth from `b`, are `tie`'s. -/
theorem tieUp_eq {O w ns cs b} (hn : ∀ m, b ≤ m → (tie O w m).Names ns)
    (hcn : ∀ (x : String) (d : Def) (v : Val), ns[x]? = some (d, some v) → v.canon = v) (hc : ∀ m, b ≤ m → ∀ e v, (e, v) ∈ cs → ∀ σ, (tie O w (m + 1)).ev σ [] e = .ok v) :
    ∀ k, tieUp O w (table w.defs) ns cs b (tieBelow O w b) k = tieBelow O w (b + k) := by
  have ht : ∀ n, (tie O w n).Table (table w.defs) := fun n x => by
    rw [table_get]; cases n <;> rfl
  have ha : ∀ n, (n != 0) = true → (tie O w n).EqAtoms := by
    intro n hn a b r e
    cases n with
    | zero => cases hn
    | succ n =>
      show (tie O w n).equal a b = _
      cases a <;> cases b <;> simp_all [atomEq, Ctx.equal, pure, Except.pure]
  have hb : ∀ n q, (match n with | 0 => none | m + 1 => some (tie O w m)) = some q → (tie O w n).Below q n := by
    intro n q e
    cases n with
    | zero => cases e
    | succ m => cases e; exact ⟨fun _ _ _ => rfl, by cases m <;> rfl, rfl, eqShape_tie O w m⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tieUp, ih]
    simp only [stepT, tieBelow, Nat.add_succ,
      Ctx.evalC_eq _ (ht _) (hn _ (Nat.le_add_right b k)) (eqShape_tie O w _) (hb _) hcn,
      Ctx.memberA_eq _ (ha _) (eqShape_tie O w _),
      cached_ev (f := fun σ ρ e => Val.canon <$> (tie O w (b + k)).eval σ ρ e)
        (fun e v h σ => hc _ (Nat.le_add_right b k) e v h σ)]
    rfl

/-- The world's names, none with a value. -/
def namesOf (w : World) : Std.HashMap String (Def × Option Val) := table (w.defs.map fun p => (p.1, p.2, none))

theorem namesOf_none (w : World) : ∀ (x : String) (d : Def) (v : Val), (namesOf w)[x]? = some (d, some v) → v.canon = v := by
  intro x d v h
  simp only [namesOf, table_get, lookup_map _ x, Option.map_map] at h
  cases hd : w.defs.lookup x <;> rw [hd] at h <;> cases h

theorem namesOf_names (O w n) : (tie O w n).Names (namesOf w) := by
  intro x
  simp only [namesOf, table_get, lookup_map _ x, Option.map_map, tie_w]
  refine ⟨by cases w.defs.lookup x <;> rfl, fun d v h => ?_⟩
  cases hd : w.defs.lookup x <;> rw [hd] at h <;> cases h

/-- `tie`, its world's definitions read from a table built once. -/
def tieFast (O : Oracle) (w : World) (n : Nat) : Ctx := (tieUp O w (table w.defs) (namesOf w) [] 0 (tie0 O w, none) n).1

@[csimp] theorem tie_fast : @tie = @tieFast := by
  funext O w n
  unfold tieFast
  have := tieUp_eq (fun m _ => namesOf_names O w m) (namesOf_none w) (fun _ _ _ _ h => by simp at h) n (O := O) (w := w) (cs := []) (b := 0)
  simp only [Nat.zero_add] at this
  exact (congrArg Prod.fst this).symm

end Manyanlib.Ref
