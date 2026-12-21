import Manyanlib.Ref.Spec.Lazy

/-!
# Types, as sets of values

A type annotation `x : T` means `x \in T`: `Ty.den` gives each type the
set it is in a model of TLAPS's axioms, and each theorem says an operator
of values in its arguments' types has its value in its result's. An
operator TLA⁺ leaves open somewhere (`f[x]` of an `x` not in `DOMAIN f`,
`Head(<<>>)`, `a \div 0`, `CHOOSE` of nothing) has its value in the type
only where it is defined: the hypothesis says where.

The sets may share values: a string is a sequence, and `<<1, 2>>` is in
`Seq(Int)` and in `Int \X Int`. A type is what a value is in, not what it
is.
-/
namespace Manyanlib.Ref.Spec

/-- A type of values. An operator's type is not one: an operator is not a
value. -/
inductive Ty where
  | bool
  | int
  | str
  /-- A type variable, or a type the specification names and leaves open. -/
  | var (a : String)
  | set (t : Ty)
  | seq (t : Ty)
  | fcn (a b : Ty)
  | tuple (ts : List Ty)
  /-- `{f1: T1, .., r}`: the fields written, and those of the row `r`. -/
  | record (fs : List (String × Ty)) (r : Option String)
  /-- `A(T1) | .. | r`: a value of one of the tags written, or of the row `r`'s. -/
  | variant (os : List (String × Ty)) (r : Option String)

/-- What type variables stand for: a set each, and of a row, fields (or
tags) with a set each. -/
structure Assign (U : Type _) where
  ty : String → U
  row : String → List (String × U)

/-- The fields written `fs`, then the row's that are not one of them. -/
def withRow {U : Type _} (ν : Assign U) (fs : List (String × U)) : Option String → List (String × U)
  | none => fs
  | some r => fs ++ (ν.row r).filter fun f => !(fs.map (·.1)).contains f.1

namespace Model
variable {U : Type _}

/-- `x \in S`, as a proposition. -/
def In (M : Model U) (x S : U) : Prop := M.holds (M.mem x S)

/-- The functions of a domain in `A` with values in `B`:
`UNION {[S -> B] : S \in SUBSET A}`. -/
def pfun (M : Model U) (A B : U) : U := M.UNION (M.setOfAll (M.SUBSET A) fun S => M.FuncSet S B)

/-- `[k1 : S1, ...]`. -/
noncomputable def recs (M : Model U) (fs : List (_root_.String × U)) : U :=
  M.EnumFuncSet (M.tuple (fs.map fun f => M.str f.1)) (M.tuple (fs.map (·.2)))

/-- `UNION {[{"A1"} -> S1], ...}`: the values `Variant(Ai, v)` of a `v` in `Si`. -/
noncomputable def vars (M : Model U) (os : List (_root_.String × U)) : U :=
  M.UNION (M.enum (os.map fun o => M.FuncSet (M.enum [M.str o.1]) o.2))

end Model

mutual
/-- The set of `t`'s values, its variables standing for what `ν` gives. -/
noncomputable def Ty.den {U : Type _} (M : Model U) (ν : Assign U) : Ty → U
  | .bool => M.enum [M.TRUE, M.FALSE]
  | .int => M.Int
  | .str => M.String
  | .var a => ν.ty a
  | .set t => M.SUBSET (t.den M ν)
  | .seq t => M.Seq (t.den M ν)
  | .fcn a b => M.pfun (a.den M ν) (b.den M ν)
  | .tuple ts => M.Product (M.tuple (Ty.dens M ν ts))
  | .record fs r => M.recs (withRow ν (Ty.denFields M ν fs) r)
  | .variant os r => M.vars (withRow ν (Ty.denFields M ν os) r)
  termination_by structural t => t

noncomputable def Ty.dens {U : Type _} (M : Model U) (ν : Assign U) : List Ty → List U
  | [] => []
  | t :: ts => t.den M ν :: Ty.dens M ν ts
  termination_by structural ts => ts

noncomputable def Ty.denFields {U : Type _} (M : Model U) (ν : Assign U) : List (String × Ty) → List (String × U)
  | [] => []
  | (x, t) :: fs => (x, t.den M ν) :: Ty.denFields M ν fs
  termination_by structural fs => fs
end

theorem Ty.dens_eq {U : Type _} (M : Model U) (ν : Assign U) : ∀ ts, Ty.dens M ν ts = ts.map (Ty.den M ν)
  | [] => rfl
  | t :: ts => by rw [Ty.dens, Ty.dens_eq M ν ts]; rfl

theorem Ty.denFields_eq {U : Type _} (M : Model U) (ν : Assign U) :
    ∀ fs, Ty.denFields M ν fs = fs.map fun f => (f.1, f.2.den M ν)
  | [] => rfl
  | (_, t) :: fs => by rw [Ty.denFields, Ty.denFields_eq M ν fs]; rfl

namespace Model
variable {U : Type _} {M : Model U}

/-! ## Booleans: of any values, as TLAPS has the connectives -/

section
variable (h : M.Axioms)
include h

theorem in_bool {x : U} : M.In x (M.enum [M.TRUE, M.FALSE]) ↔ x = M.TRUE ∨ x = M.FALSE := by
  unfold In; rw [holds_mem_enum h]; simp

theorem ty_true : M.In M.TRUE (M.enum [M.TRUE, M.FALSE]) := (in_bool h).2 (.inl rfl)
theorem ty_false : M.In M.FALSE (M.enum [M.TRUE, M.FALSE]) := (in_bool h).2 (.inr rfl)

omit h in
theorem ty_cond {A t e S : U} (ht : M.holds A → M.In t S) (he : ¬ M.holds A → M.In e S) : M.In (M.cond A t e) S := by
  by_cases ha : M.holds A
  · rw [cond_pos ha]; exact ht ha
  · rw [cond_neg ha]; exact he ha

theorem ty_not (A : U) : M.In (M.not A) (M.enum [M.TRUE, M.FALSE]) :=
  ty_cond (fun _ => ty_false h) fun _ => ty_true h
theorem ty_conj (A B : U) : M.In (M.conj A B) (M.enum [M.TRUE, M.FALSE]) :=
  ty_cond (fun _ => ty_cond (fun _ => ty_true h) fun _ => ty_false h) fun _ => ty_false h
theorem ty_disj (A B : U) : M.In (M.disj A B) (M.enum [M.TRUE, M.FALSE]) :=
  ty_cond (fun _ => ty_true h) fun _ => ty_cond (fun _ => ty_true h) fun _ => ty_false h
theorem ty_imp (A B : U) : M.In (M.imp A B) (M.enum [M.TRUE, M.FALSE]) :=
  ty_cond (fun _ => ty_cond (fun _ => ty_true h) fun _ => ty_false h) fun _ => ty_true h
theorem ty_iff (A B : U) : M.In (M.iff A B) (M.enum [M.TRUE, M.FALSE]) := ty_conj h _ _
theorem ty_eq (a b : U) : M.In (M.eq a b) (M.enum [M.TRUE, M.FALSE]) := by
  by_cases e : a = b
  · rw [holds_eq.2 e]; exact ty_true h
  · rw [eq_false e]; exact ty_false h
theorem ty_mem (a S : U) : M.In (M.mem a S) (M.enum [M.TRUE, M.FALSE]) := (in_bool h).2 (mem_bool h a S)
theorem ty_Ex (P : U → U) : M.In (M.Ex P) (M.enum [M.TRUE, M.FALSE]) := ty_eq h _ _
theorem ty_All (P : U → U) : M.In (M.All P) (M.enum [M.TRUE, M.FALSE]) := ty_not h _

/-! ## Integers -/

theorem ty_ofInt (z : _root_.Int) : M.In (M.ofInt z) M.Int := ofInt_mem_Int h z

theorem ty_uminus {a : U} (ha : M.In a M.Int) : M.In (M.uminus a) M.Int := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha
  rw [uminus_ofInt h]; exact ty_ofInt h _

theorem ty_addint {a b : U} (ha : M.In a M.Int) (hb : M.In b M.Int) : M.In (M.addint a b) M.Int := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha; obtain ⟨y, rfl⟩ := Int_ofInt h hb
  rw [addint_ofInt h]; exact ty_ofInt h _

theorem ty_subint {a b : U} (ha : M.In a M.Int) (hb : M.In b M.Int) : M.In (M.subint a b) M.Int := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha; obtain ⟨y, rfl⟩ := Int_ofInt h hb
  rw [subint_ofInt h]; exact ty_ofInt h _

theorem ty_multint {a b : U} (ha : M.In a M.Int) (hb : M.In b M.Int) : M.In (M.multint a b) M.Int := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha; obtain ⟨y, rfl⟩ := Int_ofInt h hb
  rw [multint_ofInt h]; exact ty_ofInt h _

/-- `a \div b`, of `0 < b`. -/
theorem ty_div {a b : U} (ha : M.In a M.Int) (hb : M.In b M.Int) (pos : M.holds (M.less (M.ofInt 0) b)) :
    M.In (M.div a b) M.Int := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha; obtain ⟨y, rfl⟩ := Int_ofInt h hb
  have hp := holds_conj.1 pos
  have h1 := (holds_leq_ofInt h).1 hp.1
  have h2 : (0 : _root_.Int) ≠ y := fun e => holds_not.1 hp.2 (holds_eq.2 (by rw [e]))
  rw [div_ofInt h _ _ (by omega)]; exact ty_ofInt h _

/-- `a % b`, of `0 < b`. -/
theorem ty_mod {a b : U} (ha : M.In a M.Int) (hb : M.In b M.Int) (pos : M.holds (M.less (M.ofInt 0) b)) :
    M.In (M.mod a b) M.Int :=
  ty_subint h ha (ty_multint h hb (ty_div h ha hb pos))

theorem ty_leq {a b : U} (ha : M.In a M.Int) (hb : M.In b M.Int) : M.In (M.leq a b) (M.enum [M.TRUE, M.FALSE]) := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha; obtain ⟨y, rfl⟩ := Int_ofInt h hb
  rw [leq_ofInt h]; split
  · exact ty_true h
  · exact ty_false h

theorem ty_less (a b : U) : M.In (M.less a b) (M.enum [M.TRUE, M.FALSE]) := ty_conj h _ _

/-! ## Sets -/

theorem in_set {A S : U} : M.In A (M.SUBSET S) ↔ ∀ x, M.In x A → M.In x S := holds_mem_SUBSET h

theorem ty_enum {l : List U} {S : U} (hl : ∀ x ∈ l, M.In x S) : M.In (M.enum l) (M.SUBSET S) :=
  (in_set h).2 fun x hx => hl x ((holds_mem_enum h).1 hx)

theorem ty_union {A B S : U} (hA : M.In A (M.SUBSET S)) (hB : M.In B (M.SUBSET S)) : M.In (M.union A B) (M.SUBSET S) :=
  (in_set h).2 fun x hx => ((holds_mem_union h).1 hx).elim ((in_set h).1 hA x) ((in_set h).1 hB x)

theorem ty_subsetOf {A S : U} (P : U → U) (hA : M.In A (M.SUBSET S)) : M.In (M.subsetOf A P) (M.SUBSET S) :=
  (in_set h).2 fun x hx => (in_set h).1 hA x ((holds_mem_subsetOf h).1 hx).1

theorem ty_inter {A S : U} (B : U) (hA : M.In A (M.SUBSET S)) : M.In (M.inter A B) (M.SUBSET S) := ty_subsetOf h _ hA
theorem ty_setminus {A S : U} (B : U) (hA : M.In A (M.SUBSET S)) : M.In (M.setminus A B) (M.SUBSET S) :=
  ty_subsetOf h _ hA

theorem ty_setOfAll {A T : U} {e : U → U} (he : ∀ x, M.In x A → M.In (e x) T) :
    M.In (M.setOfAll A e) (M.SUBSET T) :=
  (in_set h).2 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (holds_mem_setOfAll h).1 hy
    exact he x hx

theorem ty_SUBSET {A S : U} (hA : M.In A (M.SUBSET S)) : M.In (M.SUBSET A) (M.SUBSET (M.SUBSET S)) :=
  (in_set h).2 fun _ hB => (in_set h).2 fun x hx => (in_set h).1 hA x ((in_set h).1 hB x hx)

theorem ty_UNION {A S : U} (hA : M.In A (M.SUBSET (M.SUBSET S))) : M.In (M.UNION A) (M.SUBSET S) :=
  (in_set h).2 fun x hx => by
    obtain ⟨B, hB, hx⟩ := (holds_mem_UNION h).1 hx
    exact (in_set h).1 ((in_set h).1 hA B hB) x hx

theorem ty_intvl (a b : U) : M.In (M.intvl a b) (M.SUBSET M.Int) :=
  (in_set h).2 fun _ hx => ((holds_mem_subsetOf h).1 hx).1

omit h in
/-- `CHOOSE x \in A : P(x)`, of some such `x`. -/
theorem in_bChoose {A : U} {P : U → U} (some : M.holds (M.bEx A P)) : M.In (M.bChoose A P) A := by
  obtain ⟨x, hx, hp⟩ := holds_bEx.1 some
  exact (holds_conj.1 (M.chooseI (fun x => M.conj (M.mem x A) (P x)) x (holds_conj.2 ⟨hx, hp⟩))).1

theorem ty_bChoose {A S : U} {P : U → U} (hA : M.In A (M.SUBSET S)) (some : M.holds (M.bEx A P)) :
    M.In (M.bChoose A P) S :=
  (in_set h).1 hA _ (in_bChoose some)

/-! ## Functions -/

theorem in_pfun {f A B : U} : M.In f (M.pfun A B) ↔
    M.holds (M.isAFcn f) ∧ (∀ x, M.In x (M.DOMAIN f) → M.In x A) ∧
      ∀ x, M.In x (M.DOMAIN f) → M.In (M.fapply f x) B := by
  unfold In pfun
  rw [holds_mem_UNION h]
  constructor
  · rintro ⟨_, hB, hf⟩
    obtain ⟨S, hS, rfl⟩ := (holds_mem_setOfAll h).1 hB
    obtain ⟨h1, rfl, h3⟩ := (holds_mem_FuncSet h).1 hf
    exact ⟨h1, (holds_mem_SUBSET h).1 hS, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, (holds_mem_setOfAll h).2 ⟨M.DOMAIN f, (holds_mem_SUBSET h).2 h2, rfl⟩, (holds_mem_FuncSet h).2 ⟨h1, rfl, h3⟩⟩

theorem ty_Fcn {D A B : U} {e : U → U} (hD : M.In D (M.SUBSET A)) (he : ∀ x, M.In x D → M.In (e x) B) :
    M.In (M.Fcn D e) (M.pfun A B) :=
  (in_pfun h).2 ⟨h.fcnIsAFcn _ _, fun x hx => (in_set h).1 hD x (DOMAIN_Fcn h D e ▸ hx), fun x hx => by
    have hx' : M.In x D := DOMAIN_Fcn h D e ▸ hx
    rw [Fcn_apply h hx']; exact he x hx'⟩

/-- `f[x]`, of `x \in DOMAIN f`. -/
theorem ty_fapply {f x A B : U} (hf : M.In f (M.pfun A B)) (hx : M.In x (M.DOMAIN f)) : M.In (M.fapply f x) B :=
  ((in_pfun h).1 hf).2.2 x hx

theorem ty_DOMAIN {f A B : U} (hf : M.In f (M.pfun A B)) : M.In (M.DOMAIN f) (M.SUBSET A) :=
  (in_set h).2 ((in_pfun h).1 hf).2.1

/-- `[f EXCEPT ![k] = e]`: of any `k`, one not in `DOMAIN f` changing nothing. -/
theorem ty_except {f k e A B : U} (hf : M.In f (M.pfun A B)) (he : M.In k (M.DOMAIN f) → M.In e B) :
    M.In (M.except f k e) (M.pfun A B) := by
  obtain ⟨-, h2, h3⟩ := (in_pfun h).1 hf
  unfold except
  refine (in_pfun h).2 ⟨h.fcnIsAFcn _ _, fun x hx => h2 x (by rwa [DOMAIN_Fcn h] at hx), fun x hx => ?_⟩
  rw [DOMAIN_Fcn h] at hx
  rw [Fcn_apply h hx]; exact ty_cond (fun e' => he (holds_eq.1 e' ▸ hx)) fun _ => h3 x hx

theorem ty_FuncSet {D R A B : U} (hD : M.In D (M.SUBSET A)) (hR : M.In R (M.SUBSET B)) :
    M.In (M.FuncSet D R) (M.SUBSET (M.pfun A B)) :=
  (in_set h).2 fun f hf => by
    obtain ⟨h1, rfl, h3⟩ := (holds_mem_FuncSet h).1 hf
    exact (in_pfun h).2 ⟨h1, (in_set h).1 hD, fun x hx => (in_set h).1 hR _ (h3 x hx)⟩

/-! ## Sequences -/

theorem in_seq {s S : U} : M.In s (M.Seq S) ↔ ∃ l : List U, s = M.seqOf l ∧ ∀ x ∈ l, M.In x S := by
  unfold In
  rw [holds_mem_Seq h]
  constructor
  · rintro ⟨n, hs⟩
    obtain ⟨h1, h2, h3⟩ := (holds_mem_FuncSet h).1 hs
    let l := (List.range n).map fun (i : _root_.Nat) => M.fapply s (M.ofInt ((i : _root_.Int) + 1))
    have hl : l.length = n := by simp [l]
    refine ⟨l, ?_, fun x hx => ?_⟩
    · apply h.fcnEqual _ _ h1 (h.fcnIsAFcn _ _)
      · rw [holds_eq, DOMAIN_Fcn h, h2, hl]
      · rw [holds_bAll, DOMAIN_Fcn h]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
        have := seqOf_apply h hi
        unfold seqOf at this
        rw [holds_eq, this]; simp [l]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact h3 _ ((holds_mem_seqDom h).2 ⟨i, List.mem_range.1 hi, rfl⟩)
  · rintro ⟨l, rfl, hl⟩
    refine ⟨l.length, (holds_mem_FuncSet h).2 ⟨h.fcnIsAFcn _ _, DOMAIN_Fcn h _ _, fun x hx => ?_⟩⟩
    obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
    rw [seqOf_apply h hi]; exact hl _ (List.getElem_mem hi)

theorem ty_tuple_seq {l : List U} {S : U} (hl : ∀ x ∈ l, M.In x S) : M.In (M.tuple l) (M.Seq S) :=
  (in_seq h).2 ⟨l, tuple_eq h l, hl⟩

theorem ty_Len {s S : U} (hs : M.In s (M.Seq S)) : M.In (M.Len s) M.Int := by
  obtain ⟨l, rfl, -⟩ := (in_seq h).1 hs
  rw [Len_seqOf h]; exact ty_ofInt h _

theorem ty_concat {s t S : U} (hs : M.In s (M.Seq S)) (ht : M.In t (M.Seq S)) : M.In (M.concat s t) (M.Seq S) := by
  obtain ⟨l, rfl, hl⟩ := (in_seq h).1 hs
  obtain ⟨l', rfl, hl'⟩ := (in_seq h).1 ht
  rw [concat_seqOf h (Len_seqOf h l) (fun i hi => seqOf_apply h hi) (Len_seqOf h l') fun i hi => seqOf_apply h hi]
  exact (in_seq h).2 ⟨_, rfl, fun x hx => (List.mem_append.1 hx).elim (hl x) (hl' x)⟩

/-- `Append(s, e)`, as Sequences defines it, `s \o <<e>>`. -/
theorem ty_Append {s e S : U} (hs : M.In s (M.Seq S)) (he : M.In e S) :
    M.In (M.concat s (M.tuple [e])) (M.Seq S) :=
  ty_concat h hs (ty_tuple_seq h (by simpa using he))

/-- `s[i]`, of `i \in DOMAIN s`. -/
theorem ty_seq_fapply {s i S : U} (hs : M.In s (M.Seq S)) (hi : M.In i (M.DOMAIN s)) : M.In (M.fapply s i) S := by
  obtain ⟨n, hs⟩ := (holds_mem_Seq h).1 hs
  obtain ⟨-, h2, h3⟩ := (holds_mem_FuncSet h).1 hs
  exact h3 i (h2 ▸ hi)

/-- `Head(s)`, of `s # <<>>`. -/
theorem ty_Head {s S : U} (hs : M.In s (M.Seq S)) (ne : s ≠ M.tuple []) : M.In (M.fapply s (M.ofInt 1)) S := by
  obtain ⟨l, rfl, hl⟩ := (in_seq h).1 hs
  match l, hl, ne with
  | [], _, ne => exact absurd (tuple_eq h []).symm ne
  | x :: l, hl, _ =>
    have := seqOf_apply h (l := x :: l) (i := 0) (by simp)
    simp only [Int.natCast_zero, Int.zero_add, List.getElem_cons_zero] at this
    rw [this]; exact hl x (.head _)

/-- `Tail(s)`, of `s # <<>>`. -/
theorem ty_Tail {s S : U} (hs : M.In s (M.Seq S)) (ne : s ≠ M.tuple []) : M.In (M.tail s) (M.Seq S) := by
  obtain ⟨l, rfl, hl⟩ := (in_seq h).1 hs
  match l, hl, ne with
  | [], _, ne => exact absurd (tuple_eq h []).symm ne
  | x :: l, hl, _ =>
    rw [tail_seqOf h (x := x) (l := l) (Len_seqOf h _) fun i hi => seqOf_apply h hi]
    exact (in_seq h).2 ⟨l, rfl, fun y hy => hl y (.tail _ hy)⟩

/-- A sequence is a function of integers. -/
theorem seq_sub_pfun {s S : U} (hs : M.In s (M.Seq S)) : M.In s (M.pfun M.Int S) := by
  obtain ⟨n, hs⟩ := (holds_mem_Seq h).1 hs
  obtain ⟨h1, h2, h3⟩ := (holds_mem_FuncSet h).1 hs
  refine (in_pfun h).2 ⟨h1, fun x hx => ?_, fun x hx => h3 x (h2 ▸ hx)⟩
  rw [h2] at hx; exact (in_set h).1 (ty_intvl h _ _) x hx

/-! ## Tuples and records -/

theorem ty_tuple {l Ss : List U} (hl : l.length = Ss.length)
    (he : ∀ i (h1 : i < l.length) (h2 : i < Ss.length), M.In l[i] Ss[i]) :
    M.In (M.tuple l) (M.Product (M.tuple Ss)) := by
  unfold In
  rw [holds_mem_Product h, tuple_eq h]
  refine ⟨h.fcnIsAFcn _ _, by unfold seqOf; rw [DOMAIN_Fcn h, hl], fun i hi => ?_⟩
  rw [seqOf_apply h (by omega)]; exact he i (by omega) hi

/-- `t[i]`, `i` a numeral of `1..n`. -/
theorem ty_proj {t : U} {Ss : List U} (ht : M.In t (M.Product (M.tuple Ss))) {i : _root_.Nat} (hi : i < Ss.length) :
    M.In (M.fapply t (M.ofInt (i + 1))) Ss[i] :=
  ((holds_mem_Product h).1 ht).2.2 i hi

/-- `r.k`, `k` a field of the type's. -/
theorem ty_field {r : U} {ks Ss : List U} (hl : ks.length = Ss.length)
    (hr : M.In r (M.EnumFuncSet (M.tuple ks) (M.tuple Ss))) {i : _root_.Nat} (h1 : i < ks.length) (h2 : i < Ss.length) :
    M.In (M.fapply r ks[i]) Ss[i] :=
  ((holds_mem_EnumFuncSet h hl).1 hr).2.2 i h1 h2

/-- A function on just the fields, each value in its field's type:
`[k1 |-> e1, ...]`. -/
theorem ty_record {ks Ss : List U} {e : U → U} (hl : ks.length = Ss.length)
    (he : ∀ i (h1 : i < ks.length) (h2 : i < Ss.length), M.In (e ks[i]) Ss[i]) :
    M.In (M.Fcn (M.enum ks) e) (M.EnumFuncSet (M.tuple ks) (M.tuple Ss)) := by
  unfold In
  rw [holds_mem_EnumFuncSet h hl]
  refine ⟨h.fcnIsAFcn _ _, DOMAIN_Fcn h _ _, fun i h1 h2 => ?_⟩
  rw [Fcn_apply h ((holds_mem_enum h).2 (List.getElem_mem h1))]; exact he i h1 h2

end

end Model
end Manyanlib.Ref.Spec
