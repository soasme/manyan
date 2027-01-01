import Manyanlib.Ref.Twin
import Manyanlib.Ref.Unbind
import Manyanlib.Ref.Canon
import Manyanlib.Ref.Sets

/-!
# A fragment of the language, by induction

The evaluator's answers for a fragment of the language, by induction
over its expressions (`Frag`, by kind). A kind (`Kind`) is atoms,
Booleans, functions from atoms to a kind, or sets of a kind; so sets of
sets, sets of functions and functions to sets are kinds, at any depth.
The fragment:
- of any kind: `LET x == d IN e` and names defined, as `x == d`; and
  operators with arguments, as `f(x) == d`, applied, each parameter
  bound as the evaluator binds it (an operator for a `LAMBDA` or an
  operator's name); `IF p THEN a ELSE b`, the branch taken in the
  fragment; `CASE p1 -> e1 [] ... [] OTHER -> e`, its guards in the
  fragment and the arms whose guards hold (`OTHER`'s if none does,
  else some must), their values equal; names bound to values of the kind; `f[a]` for `a` in
  `DOMAIN f`; `Head(s)` of a sequence not empty; and `CHOOSE x \in S : p` where a member satisfies `p`
  and each member is a value's (`Den.Rep`), for χ a choice function
  (its choice among them, `δ.choose`);
- atoms: literals; `Len(s)` of a sequence; `Cardinality(S)` of a set of any kind with a
  number of members (`Den.Count`: as FiniteSets counts them, `=` telling
  them apart); and `+`, `-`, `*`, `\div`, `%`, `^` and the minus of
  integers where they have a value;
- sets of any kind: set literals, `\cup`, `\cap`, `\`, `{x \in S : p}`
  and `{e : x \in S}`, `UNION S`; and of atoms, `a..b` and `DOMAIN f`;
- functions from atoms: `[x \in S |-> e]`, records and tuples (`r.f` is
  `r["f"]`), and `[f EXCEPT !p = e, ...]`, each path `p` of atoms down
  functions, its `e` of the kind there for each `@`; and recursive
  functions `f[x \in S] == e` to a plain kind (atoms, Booleans, and
  sets of a plain kind), or to functions to one that `e` builds
  enumerated (`Table`: a tuple, a record, an `EXCEPT`), where a function
  solves `e` for `f` (`D.fix`); and of sequences (functions on `1..n`),
  `Append(s, e)`, `Tail(s)` of one not empty, and `s \o t`;
- Booleans: `=`, `#`, `\in`, `\notin` and `\subseteq` of any kind;
  `\in` of `SUBSET S`, `[S -> T]`, `[f1 : S1, ...]`, `S1 \X ... \X Sn`
  and `Seq(S)`;
  `/\`, `\/`, `~`, `=>`, `<=>`, `\A x \in S : p` and `\E x \in S : p`
  over a set of any kind; and `<`, `<=`, `>`, `>=` of integers.

A binder's body is in the fragment for each member of its set and each
value as the member, with the name bound to it (a function's body also
with `$self` bound, as the evaluator applies it). `den` gives each
expression its denotation, of its kind (`Den`, `D`): an atom, a
proposition, a function (its domain and values) or a set (a predicate,
its members those `=` to one it holds of: `Den.eqv`, `Den.mem`), from
its names' denotations, its operators' as functions of their
arguments', and the kinds of its literals and binders (`δ`).

The theorem (`Frag.good`): at any depth, an expression of the fragment
is `unknown` or has a value as its denotation says (`Good`, `FitsD`);
it is never `undef`. `Fits` says, by recursion on the kind, when a value
is as a denotation says. A set of atoms is `Atoms`: enumerated or kept
unevaluated, membership in it is `unknown` or answers by the
denotation. A set of another kind is enumerated, its elements as its
members say (`Elems`). A function is `Fcn`: enumerated, its pairs are
the denotation's; kept unevaluated, its body is `unknown` or a value as
the denotation's; and `force` keeps it. Equality answers by the
denotations (`Fits.eq_good`, by induction on the kind), and so does
membership. These are claims about answers only, made at a level `j`
and a depth `k` (`Fits j k`): valid at level `j` for what an evaluation
of depth up to `k` observes, and at level `j - 1` for the rest. The
fragment is claimed so too (`Frag j k`), and holds at each `(j', k')`
below (`Below`, `Frag.mono`). `Frag.sound`, by induction on the level,
then the depth, then the expression, gives an answer at each depth up
to `k` as claimed at `(j, k)`: a value kept unevaluated answers at
level `j` by the theorem one level down. A recursive function's body,
below a depth, applies the function only below it: so by induction on
the level and the depth it is as claimed, its values claimed alike at
every depth (`Settled`; `recfcn_fits`; `exF_one`, `exG_one`, `exH_one`:
examples). So a Boolean of the fragment answers, where it
answers, its denotation, and two environments whose names denote alike
(one `δ` for both), however their values are written, give it the same
answer (`Frag.twins`).
-/
namespace Manyanlib.Ref

theorem Binder.eq_of_beq {b c : Binder} (h : (b == c) = true) : b = c := by
  cases b <;> cases c <;> first | rfl | exact nomatch h

mutual
/-- Expressions written alike are one. -/
theorem Expr.eq_of_same : ∀ (a : Expr) {b : Expr}, a.same b = true → a = b
  | .bool _, b, h | .int _, b, h | .str _, b, h | .name _, b, h => by
    cases b <;> simp_all [Expr.same]
  | .op _ as, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1, Expr.eq_of_sameList as h.2]
  | .bind _ _ s e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [Binder.eq_of_beq h.1.1.1, h.1.1.2, Expr.eq_of_same s h.1.2, Expr.eq_of_same e h.2]
  | .lambda _ e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1, Expr.eq_of_same e h.2]
  | .record as, b, h => by
    cases b <;> simp only [Expr.same, reduceCtorEq] at h
    rw [Expr.eq_of_sameFields as h]
  | .recordSet as, b, h => by
    cases b <;> simp only [Expr.same, reduceCtorEq] at h
    rw [Expr.eq_of_sameFields as h]
  | .except e as, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, reduceCtorEq] at h
    rw [Expr.eq_of_same e h.1, Expr.eq_of_sameUpdates as h.2]
  | .letIn _ _ d e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1, h.1.1.2, Expr.eq_of_same d h.1.2, Expr.eq_of_same e h.2]
  | .case as (some e), b, h => by
    cases b with
    | case bs o =>
      cases o <;> simp only [Expr.same, Bool.and_eq_true, reduceCtorEq] at h
      rw [Expr.eq_of_sameArms as h.1, Expr.eq_of_same e h.2]
    | _ => simp [Expr.same] at h
  | .case as none, b, h => by
    cases b with
    | case bs o =>
      cases o <;> simp only [Expr.same, reduceCtorEq] at h
      rw [Expr.eq_of_sameArms as h]
    | _ => simp [Expr.same] at h
theorem Expr.eq_of_sameList : ∀ (l : List Expr) {l' : List Expr}, Expr.sameList l l' = true → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [Expr.sameList, Bool.and_eq_true] at h
    rw [Expr.eq_of_same a h.1, Expr.eq_of_sameList l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameFields : ∀ (l : List (String × Expr)) {l' : List (String × Expr)}, Expr.sameFields l l' = true → l = l'
  | [], [], _ => rfl
  | (x, a) :: l, (y, b) :: l', h => by
    simp only [Expr.sameFields, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameFields l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameUpdates : ∀ (l : List (List Expr × Expr)) {l' : List (List Expr × Expr)}, Expr.sameUpdates l l' = true → l = l'
  | [], [], _ => rfl
  | (p, a) :: l, (q, b) :: l', h => by
    simp only [Expr.sameUpdates, Bool.and_eq_true] at h
    rw [Expr.eq_of_sameList p h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameUpdates l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameArms : ∀ (l : List (Expr × Expr)) {l' : List (Expr × Expr)}, Expr.sameArms l l' = true → l = l'
  | [], [], _ => rfl
  | (p, a) :: l, (q, b) :: l', h => by
    simp only [Expr.sameArms, Bool.and_eq_true] at h
    rw [Expr.eq_of_same p h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameArms l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
end

/-- The operators `op` treats apart from the rest. -/
def special : List String :=
  ["IF", "$in", "'", "UNCHANGED", "ENABLED", "[]", "<>", "=", "#", "[A]_", "<<A>>_", "~>", "WF_", "SF_",
   "/\\", "\\/", "=>", "\\cdot"]

theorem op_strict (c : Ctx) {σ ρ o args} (hl : c.lookup ρ o = none) (ho : o ∉ special) :
    c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
  simp only [special, List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
  unfold Ctx.op; rw [hl]
  split
  · simp at *
  · simp at *
  · simp [ho]
  · split <;> simp_all
  · split <;> simp_all
  · rfl

/-- `/\`, `\/` and `=>` are `connective`. -/
theorem op_conn (c : Ctx) {σ ρ o a v} (hl : c.lookup ρ o = none) (ho : o = "/\\" ∨ o = "\\/" ∨ o = "=>") :
    c.op σ ρ o [a, v] = .bool <$>
      connective o (c.ev σ ρ a >>= asBool) (c.ev σ ρ v >>= asBool) := by
  unfold Ctx.op; rw [hl]
  rcases ho with rfl | rfl | rfl <;> rfl

/-! ## Kinds and denotations -/

/-- The kinds of the fragment's values: atoms, Booleans, functions from
atoms to values of a kind, and sets of values of a kind. -/
inductive Kind | atom | bool | fcn (κ : Kind) | set (κ : Kind)
  deriving DecidableEq

/-- What a kind's sets or functions are of. -/
def Kind.elem : Kind → Kind
  | .set κ | .fcn κ => κ
  | κ => κ

/-- What a value of a kind denotes: an atom; a proposition; a function, on
the atoms its domain holds of, to denotations of its kind; a set, the
denotations it holds of, and those `=` to them. -/
def Den : Kind → Type
  | .atom => Val
  | .bool => Prop
  | .fcn κ => (Val → Prop) × (Val → Den κ)
  | .set κ => Den κ → Prop

attribute [reducible] Den

namespace Den

/-- A denotation for what has none: empty, where a set or a function. -/
def none : (κ : Kind) → Den κ
  | .atom => Val.bool false
  | .bool => False
  | .fcn κ => ((fun _ => False, fun _ => none κ) : (Val → Prop) × (Val → Den κ))
  | .set κ => ((fun _ => False) : Den κ → Prop)

instance (κ : Kind) : Nonempty (Den κ) := ⟨none κ⟩

/-- `=` between denotations of a kind. -/
def eqv : (κ : Kind) → Den κ → Den κ → Prop
  | .atom, u, v => u = v
  | .bool, p, q => (p ↔ q)
  | .fcn κ, f, g => (∀ v, f.1 v ↔ g.1 v) ∧ ∀ v, f.1 v → eqv κ (f.2 v) (g.2 v)
  | .set κ, S, T => ∀ d, (∃ d', S d' ∧ eqv κ d d') ↔ (∃ d', T d' ∧ eqv κ d d')

/-- Membership in a set: of a denotation `=` to one it holds of (of an
atom, it holds of it). -/
def mem : (κ : Kind) → Den (.set κ) → Den κ → Prop
  | .atom, S, v => S v
  | κ, S, d => ∃ d', S d' ∧ eqv κ d d'

theorem eqv_refl : ∀ (κ : Kind) (d : Den κ), eqv κ d d
  | .atom, _ => rfl
  | .bool, _ => Iff.rfl
  | .fcn κ, f => ⟨fun _ => Iff.rfl, fun v _ => eqv_refl κ (f.2 v)⟩
  | .set _, _ => fun _ => Iff.rfl

theorem eqv_symm : ∀ {κ : Kind} {d d' : Den κ}, eqv κ d d' → eqv κ d' d
  | .atom, _, _, h => h.symm
  | .bool, _, _, h => h.symm
  | .fcn _, _, _, h => ⟨fun v => (h.1 v).symm, fun v hv => eqv_symm (h.2 v ((h.1 v).2 hv))⟩
  | .set _, _, _, h => fun d => (h d).symm

theorem eqv_trans : ∀ {κ : Kind} {a b c : Den κ}, eqv κ a b → eqv κ b c → eqv κ a c
  | .atom, _, _, _, h, h' => h.trans h'
  | .bool, _, _, _, h, h' => h.trans h'
  | .fcn _, _, _, _, h, h' =>
    ⟨fun v => (h.1 v).trans (h'.1 v), fun v hv => eqv_trans (h.2 v hv) (h'.2 v ((h.1 v).1 hv))⟩
  | .set _, _, _, _, h, h' => fun d => (h d).trans (h' d)

theorem mem_iff : ∀ {κ : Kind} {S : Den (.set κ)} {d : Den κ}, mem κ S d ↔ ∃ d', S d' ∧ eqv κ d d'
  | .atom, _, _ => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  | .bool, _, _ | .fcn _, _, _ | .set _, _, _ => Iff.rfl

theorem mem_congr {κ} {S : Den (.set κ)} {d d'} (h : mem κ S d) (e : eqv κ d d') : mem κ S d' :=
  let ⟨d'', h, e'⟩ := mem_iff.1 h
  mem_iff.2 ⟨d'', h, eqv_trans (eqv_symm e) e'⟩

/-- `=` of sets: the same members. -/
theorem eqv_set {κ} {S T : Den (.set κ)} : eqv (.set κ) S T ↔ ∀ d, mem κ S d ↔ mem κ T d := by
  simp only [eqv, mem_iff]

/-- `S` has `n` members: `n` of them, no two `=`, one `=` to each. -/
def Count (κ : Kind) (S : Den (.set κ)) (n : Nat) : Prop :=
  ∃ ys : List (Den κ), ys.length = n ∧ (∀ y ∈ ys, mem κ S y) ∧ (∀ y, mem κ S y → ∃ y' ∈ ys, eqv κ y y') ∧
    ys.Pairwise fun a b => ¬ eqv κ a b

theorem Count.le {κ S n m} (h : Count κ S n) (h' : Count κ S m) : n ≤ m := by
  obtain ⟨ys, rfl, hm, -, hp⟩ := h
  obtain ⟨zs, rfl, -, hc, -⟩ := h'
  exact pigeon (eqv κ) (hp.imp fun hn _ _ e1 e2 => hn (eqv_trans e1 (eqv_symm e2))) fun u hu => hc u (hm u hu)

open Classical in
/-- How many members `S` has, as FiniteSets' `Cardinality` counts them. -/
noncomputable def card (κ : Kind) (S : Den (.set κ)) : Nat :=
  if h : ∃ n, Count κ S n then Classical.choose h else 0

theorem card_eq {κ S n} (h : Count κ S n) : card κ S = n := by
  have hx : ∃ n, Count κ S n := ⟨n, h⟩
  unfold card; rw [dif_pos hx]
  have := Classical.choose_spec hx
  exact Nat.le_antisymm (Count.le this h) (Count.le h this)

/-- A function's pairs, a set's elements: none, of other values. -/
def _root_.Manyanlib.Ref.Val.pairs : Val → List (Val × Val)
  | .fcn g => g
  | _ => []

def _root_.Manyanlib.Ref.Val.elems : Val → List Val
  | .set l => l
  | _ => []

open Classical in
/-- What a value with nothing kept unevaluated denotes, read as a kind. -/
noncomputable def ofVal : (κ : Kind) → Val → Den κ
  | .atom, v => v
  | .bool, v => v = .bool true
  | .fcn κ, v => ((fun a => ∃ q ∈ v.pairs, q.1 = a,
      fun a => if h : ∃ q ∈ v.pairs, q.1 = a then ofVal κ h.choose.2 else none κ) : (Val → Prop) × (Val → Den κ))
  | .set κ, v => ((fun d => ∃ u ∈ v.elems, d = ofVal κ u) : Den κ → Prop)

/-- `v`, enumerated through and through, is a value as `d` says. -/
def Rep : (κ : Kind) → Val → Den κ → Prop
  | .atom, v, d => v = d
  | .bool, v, p => ∃ b, v = .bool b ∧ (b = true ↔ p)
  | .fcn κ, v, f => ∃ g, v = .fcn g ∧ (∀ q ∈ g, f.1 q.1 ∧ q.1.atom ∧ Rep κ q.2 (f.2 q.1)) ∧
      ∀ a, f.1 a → ∃ q ∈ g, q.1 = a
  | .set κ, v, S => ∃ l, v = .set l ∧ (∀ u ∈ l, ∃ d, mem κ S d ∧ Rep κ u d) ∧
      ∀ d, mem κ S d → ∃ u ∈ l, Rep κ u d

open Classical in
/-- A value read back is `=` to what it represents. -/
theorem ofVal_rep : ∀ {κ : Kind} {v : Val} {d : Den κ}, Rep κ v d → eqv κ (ofVal κ v) d
  | .atom, _, _, h => h
  | .bool, _, _, ⟨b, e, hb⟩ => by subst e; simp only [ofVal, eqv, Val.bool.injEq]; exact hb
  | .fcn κ, _, f, ⟨g, e, h1, h2⟩ => by
    subst e
    refine ⟨fun a => ⟨fun ⟨q, hq, e⟩ => e ▸ (h1 q hq).1, fun ha => h2 a ha⟩, fun a ha => ?_⟩
    have ha' : ∃ q ∈ (Val.fcn g).pairs, q.1 = a := ha
    show eqv κ (if h : ∃ q ∈ (Val.fcn g).pairs, q.1 = a then ofVal κ h.choose.2 else none κ) (f.2 a)
    rw [dite_eq_left ha']
    obtain ⟨hq, e⟩ := ha'.choose_spec
    have := ofVal_rep (h1 _ hq).2.2
    rw [e] at this
    exact this
  | .set κ, _, S, ⟨l, e, h1, h2⟩ => by
    subst e
    refine eqv_set.2 fun d => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := mem_iff.1 h
      obtain ⟨d', hd', hr⟩ := h1 u hu
      exact mem_congr hd' (eqv_symm (eqv_trans e (ofVal_rep hr)))
    · obtain ⟨u, hu, hr⟩ := h2 d h
      exact mem_iff.2 ⟨_, ⟨u, hu, rfl⟩, eqv_symm (ofVal_rep hr)⟩

end Den

/-- A denotation, of its kind. -/
structure D where
  κ : Kind
  d : Den κ

namespace D

/-- The denotation of kind `κ`, if it is one. -/
def get (κ : Kind) (x : D) : Den κ := if h : x.κ = κ then h ▸ x.d else Den.none κ

@[simp] theorem get_mk (κ : Kind) (d : Den κ) : (D.mk κ d).get κ = d := by simp [get]

@[simp] theorem get_self (x : D) : x.get x.κ = x.d := by simp [get]

theorem mk_inj {κ : Kind} {d d' : Den κ} (h : D.mk κ d = D.mk κ d') : d = d' := by
  simpa using congrArg (get κ) h

/-- A Boolean's truth. -/
def holds (x : D) : Prop := x.get .bool

/-- A set literal of `κ`s: those its elements denote. -/
def lit (κ : Kind) (ds : List D) : D := ⟨.set κ, fun y => D.mk κ y ∈ ds⟩

open Classical in
/-- What the pairs map `v` to, of kind `κ`. -/
noncomputable def tableG (κ : Kind) (l : List (Val × D)) (v : Val) : Den κ :=
  if h : ∃ y, (v, D.mk κ y) ∈ l then h.choose else Den.none κ

/-- The function of `κ`s of its pairs, enumerated. -/
noncomputable def table (κ : Kind) (l : List (Val × D)) : D :=
  ⟨.fcn κ, ((fun v => v ∈ l.map Prod.fst, tableG κ l) : (Val → Prop) × (Val → Den κ))⟩

theorem table_unique {v d d'} : ∀ {l : List (Val × D)}, (l.map Prod.fst).Nodup → (v, d) ∈ l → (v, d') ∈ l → d = d'
  | [], _, h, _ => by cases h
  | (k, e) :: l, hn, h, h' => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl⟩ | h
    · rcases h' with ⟨-, rfl⟩ | h'
      · rfl
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h') hn.1
    · rcases h' with ⟨rfl, rfl⟩ | h'
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hn.1
      · exact table_unique hn.2 h h'

theorem tableG_eq {κ} {l : List (Val × D)} (hn : (l.map Prod.fst).Nodup) {v} {y : Den κ} (h : (v, D.mk κ y) ∈ l) :
    tableG κ l v = y := by
  have he : ∃ y, (v, D.mk κ y) ∈ l := ⟨y, h⟩
  simp only [tableG, he, ↓reduceDIte]
  exact mk_inj (table_unique hn he.choose_spec h)

open Classical in
/-- `[d EXCEPT !ks = e]`: down the path of keys, the value there replaced
by `F` of it, `F` giving `e` from `@`, of the kind there. -/
noncomputable def update : D → List D → (D → D) → D
  | x, [], F => ⟨x.κ, (F x).get x.κ⟩
  | ⟨.fcn κ, f⟩, k :: ks, F => ⟨.fcn κ, ((f.1, fun v => if v = k.get .atom then (update ⟨κ, f.2 v⟩ ks F).get κ
      else f.2 v) : (Val → Prop) × (Val → Den κ))⟩
  | x, _ :: _, _ => x

/-- `\cup`, `\cap` and `\` of sets: the members `op` keeps. -/
def setOp (op : Prop → Prop → Prop) : D → D → D
  | ⟨.set κ, S⟩, b => ⟨.set κ, fun y => op (Den.mem κ S y) (Den.mem κ (b.get (.set κ)) y)⟩
  | _, _ => ⟨.bool, False⟩

/-- A function on `P` its body maps to itself, if there is one: `body F v`
is the body at `v` with the function `F`. -/
noncomputable def fix (κ : Kind) (P : Val → Prop) (body : Den (.fcn κ) → Val → Den κ) : Val → Den κ :=
  Classical.epsilon fun G => ∀ v, P v → G v = body ((P, G) : (Val → Prop) × (Val → Den κ)) v

theorem fix_spec {κ} {P : Val → Prop} {body : Den (.fcn κ) → Val → Den κ}
    (h : ∃ G, ∀ v, P v → G v = body ((P, G) : (Val → Prop) × (Val → Den κ)) v) :
    ∀ v, P v → fix κ P body v = body ((P, fix κ P body) : (Val → Prop) × (Val → Den κ)) v :=
  Classical.epsilon_spec h

/-- The operators of two integers (`arith`). -/
def intOps : List String := ["+", "-", "*", "\\div", "%", "^", "<", "<=", ">", ">=", ".."]

/-- An operator of integers applied to two, false where it has no
value. -/
def arith (o : String) (m n : Int) : D :=
  match o with
  | "+" => ⟨.atom, .int (m + n)⟩
  | "-" => ⟨.atom, .int (m - n)⟩
  | "*" => ⟨.atom, .int (m * n)⟩
  | "\\div" => if 0 < n then ⟨.atom, .int (m / n)⟩ else ⟨.bool, False⟩
  | "%" => if 0 < n then ⟨.atom, .int (m % n)⟩ else ⟨.bool, False⟩
  | "^" => if 0 < n ∨ n = 0 ∧ m ≠ 0 then ⟨.atom, .int (m ^ n.toNat)⟩
           else if m = 1 ∨ m = -1 then ⟨.atom, .int (m ^ n.natAbs)⟩ else ⟨.bool, False⟩
  | "<" => ⟨.bool, m < n⟩
  | "<=" => ⟨.bool, m ≤ n⟩
  | ">" => ⟨.bool, m > n⟩
  | ">=" => ⟨.bool, m ≥ n⟩
  | ".." => ⟨.set .atom, ((fun v => ∃ i, v = .int i ∧ m ≤ i ∧ i ≤ n) : Val → Prop)⟩
  | _ => ⟨.bool, False⟩
end D

/-- The denotations of names, of operators with arguments as functions
of their arguments', the choice function `CHOOSE` denotes by, and the
kinds of the expressions their parts do not give one: set literals,
tuples, records, and the sets and functions binders build. -/
structure DEnv where
  val : String → D
  op : String → List D → D
  choose : (Val → Prop) → Val
  kind : Expr → Kind

/-- `δ` with `x` denoting `d`. -/
def DEnv.bind (δ : DEnv) (x : String) (d : D) : DEnv :=
  { δ with val := fun y => if y = x then d else δ.val y }

/-- `δ` with each name of the list denoting its pair's, the first of a
name where there are two. -/
def DEnv.binds (δ : DEnv) : List (String × D) → DEnv
  | [] => δ
  | (x, d) :: l => (δ.binds l).bind x d

/-- `δ` with the operator `f` denoting `F`. -/
def DEnv.bindOp (δ : DEnv) (f : String) (F : List D → D) : DEnv :=
  { δ with op := fun y => if y = f then F else δ.op y }

/-- A tuple's indices, `1..n`. -/
def keys (n : Nat) : List Val := (List.range n).map fun i => Val.int (i + 1 : Nat)

theorem tuple_keys (vs : List Val) : tuple vs = .fcn ((keys vs.length).zip vs) := rfl

/-! ## Denotations -/

/-- Functions on `keys`, each key's value of its set, as denotations. -/
def Den.recs {κ} (keys : List Val) (Ts : Val → Den (.set κ)) : Den (.set (.fcn κ)) :=
  fun f => (∀ v, f.1 v ↔ v ∈ keys) ∧ ∀ v ∈ keys, Den.mem κ (Ts v) (f.2 v)

/-- The functions from `S` to `T`, as denotations. -/
def Den.funs {κ} (S : Val → Prop) (T : Den (.set κ)) : Den (.set (.fcn κ)) :=
  fun f => (∀ v, f.1 v ↔ S v) ∧ ∀ v, S v → Den.mem κ T (f.2 v)

/-- A sequence of length `n`: a function on `1..n`. -/
def Den.IsSeq {κ} (g : Den (.fcn κ)) (n : Nat) : Prop := ∀ v, g.1 v ↔ v ∈ keys n

open Classical in
/-- A sequence's length (0 for a function that is not one). -/
noncomputable def Den.lenN {κ} (g : Den (.fcn κ)) : Nat := if h : ∃ n, g.IsSeq n then choose h else 0

/-- `v + k` of a number, as a key. -/
def Val.shift (k : Int) : Val → Val
  | .int i => .int (i + k)
  | v => v

open Classical in
/-- `Append(s, e)`. -/
noncomputable def Den.append {κ} (g : Den (.fcn κ)) (y : Den κ) : Den (.fcn κ) :=
  ((fun v => v ∈ keys (g.lenN + 1), fun v => if v = .int ((g.lenN + 1 : Nat) : Int) then y else g.2 v) :
    (Val → Prop) × (Val → Den κ))

/-- `Tail(s)`. -/
def Den.tail {κ} (g : Den (.fcn κ)) : Den (.fcn κ) :=
  ((fun v => v ∈ keys (g.lenN - 1), fun v => g.2 (v.shift 1)) : (Val → Prop) × (Val → Den κ))

open Classical in
/-- `s \o t`. -/
noncomputable def Den.concat {κ} (g h : Den (.fcn κ)) : Den (.fcn κ) :=
  ((fun v => v ∈ keys (g.lenN + h.lenN),
    fun v => if v ∈ keys g.lenN then g.2 v else h.2 (v.shift (-(g.lenN : Int)))) : (Val → Prop) × (Val → Den κ))

/-- Operators of one argument, as Sequences defines them; else `δ`'s. -/
noncomputable def D.op1 (δ : DEnv) (o : String) (x : D) : D :=
  match o, x with
  | "Len", ⟨.fcn _, g⟩ => ⟨.atom, .int (g.lenN : Int)⟩
  | "Head", ⟨.fcn κ, g⟩ => ⟨κ, g.2 (.int 1)⟩
  | "Tail", ⟨.fcn κ, g⟩ => ⟨.fcn κ, g.tail⟩
  | _, _ => δ.op o [x]

/-- Operators of two arguments, as Sequences defines them; else `δ`'s. -/
noncomputable def D.op2 (δ : DEnv) (o : String) (x y : D) : D :=
  match o, x with
  | "Append", ⟨.fcn κ, g⟩ => ⟨.fcn κ, g.append (y.get κ)⟩
  | "\\o", ⟨.fcn κ, g⟩ => ⟨.fcn κ, g.concat (y.get (.fcn κ))⟩
  | _, _ => δ.op o [x, y]

mutual
/-- The denotation of an expression, `δ` giving the names theirs. -/
noncomputable def den (δ : DEnv) : Expr → D
  | .bool b => ⟨.atom, .bool b⟩
  | .int n => ⟨.atom, .int n⟩
  | .str s => ⟨.atom, .str s⟩
  | .name x => δ.val x
  | e@(.op "{}" ts) => D.lit (δ.kind e).elem (dens δ ts)
  | e@(.op "<<>>" ts) => D.table (δ.kind e).elem ((keys ts.length).zip (dens δ ts))
  | e@(.op "\\X" ts) => ⟨.set (.fcn (δ.kind e).elem.elem),
      Den.recs (keys ts.length) (D.tableG (.set (δ.kind e).elem.elem) ((keys ts.length).zip (dens δ ts)))⟩
  | e@(.record fields) => D.table (δ.kind e).elem (denFields δ fields)
  | e@(.recordSet fields) => ⟨.set (.fcn (δ.kind e).elem.elem),
      Den.recs (fields.map fun p => Val.str p.1) (D.tableG (.set (δ.kind e).elem.elem) (denFields δ fields))⟩
  | .except f us => denUpdates δ (den δ f) us
  | .op "\\cup" [a, b] => D.setOp Or (den δ a) (den δ b)
  | .op "\\cap" [a, b] => D.setOp And (den δ a) (den δ b)
  | .op "\\" [a, b] => D.setOp (fun p q => p ∧ ¬ q) (den δ a) (den δ b)
  | .op "=" [a, b] => ⟨.bool, Den.eqv (den δ a).κ (den δ a).d ((den δ b).get (den δ a).κ)⟩
  | .op "\\in" [a, b] => ⟨.bool, Den.mem (den δ a).κ ((den δ b).get (.set (den δ a).κ)) (den δ a).d⟩
  | .op "\\subseteq" [a, b] => ⟨.bool, ∀ v, Den.mem (den δ a).κ.elem ((den δ a).get (.set (den δ a).κ.elem)) v →
      Den.mem (den δ a).κ.elem ((den δ b).get (.set (den δ a).κ.elem)) v⟩
  | .op "/\\" [p, q] => ⟨.bool, (den δ p).holds ∧ (den δ q).holds⟩
  | .op "\\/" [p, q] => ⟨.bool, (den δ p).holds ∨ (den δ q).holds⟩
  | .op "~" [p] => ⟨.bool, ¬ (den δ p).holds⟩
  | .op "=>" [p, q] => ⟨.bool, (den δ p).holds → (den δ q).holds⟩
  | .op "<=>" [p, q] => ⟨.bool, (den δ p).holds ↔ (den δ q).holds⟩
  | .op "#" [a, b] => ⟨.bool, ¬ Den.eqv (den δ a).κ (den δ a).d ((den δ b).get (den δ a).κ)⟩
  | .op "\\notin" [a, b] => ⟨.bool, ¬ Den.mem (den δ a).κ ((den δ b).get (.set (den δ a).κ)) (den δ a).d⟩
  | .op "-." [a] => match (den δ a).get .atom with
    | .int m => ⟨.atom, .int (-m)⟩
    | _ => ⟨.bool, False⟩
  | .op "->" [s, t] => match den δ s, den δ t with
    | ⟨.set .atom, S⟩, ⟨.set κ, T⟩ => ⟨.set (.fcn κ), Den.funs S T⟩
    | _, _ => ⟨.bool, False⟩
  | .op "SUBSET" [s] => match den δ s with
    | ⟨.set κ, S⟩ => ⟨.set (.set κ), fun T => ∀ y, Den.mem κ T y → Den.mem κ S y⟩
    | _ => ⟨.bool, False⟩
  | .op "Seq" [s] => match den δ s with
    | ⟨.set κ, S⟩ => ⟨.set (.fcn κ), fun f => ∃ n, Den.recs (keys n) (fun _ => S) f⟩
    | _ => ⟨.bool, False⟩
  | .op "UNION" [s] => match den δ s with
    | ⟨.set (.set κ), S⟩ => ⟨.set κ, fun y => ∃ T, Den.mem (.set κ) S T ∧ Den.mem κ T y⟩
    | _ => ⟨.bool, False⟩
  | .op "Cardinality" [s] => match den δ s with
    | ⟨.set κ, S⟩ => ⟨.atom, .int (Den.card κ S)⟩
    | _ => ⟨.bool, False⟩
  | .op "DOMAIN" [f] => match den δ f with
    | ⟨.fcn _, g⟩ => ⟨.set .atom, g.1⟩
    | _ => ⟨.bool, False⟩
  | .op "app" [f, a] => match den δ f with
    | ⟨.fcn κ, g⟩ => ⟨κ, g.2 ((den δ a).get .atom)⟩
    | _ => ⟨.bool, False⟩
  | .op o [a, b] =>
    if o ∈ D.intOps then
      match (den δ a).get .atom, (den δ b).get .atom with
      | .int m, .int n => D.arith o m n
      | _, _ => ⟨.bool, False⟩
    else D.op2 δ o (den δ a) (den δ b)
  | .op o [a] => D.op1 δ o (den δ a)
  | .bind .filter x s p => match den δ s with
    | ⟨.set κ, S⟩ => ⟨.set κ, fun y => Den.mem κ S y ∧ (den (δ.bind x ⟨κ, y⟩) p).holds⟩
    | _ => ⟨.bool, False⟩
  | e@(.bind .map x s b) => match den δ s with
    | ⟨.set κ, S⟩ => ⟨.set (δ.kind e).elem, fun z => ∃ y, Den.mem κ S y ∧
        den (δ.bind x ⟨κ, y⟩) b = ⟨(δ.kind e).elem, z⟩⟩
    | _ => ⟨.bool, False⟩
  | .bind .all x s p => ⟨.bool, match den δ s with
    | ⟨.set κ, S⟩ => ∀ y, Den.mem κ S y → (den (δ.bind x ⟨κ, y⟩) p).holds
    | _ => False⟩
  | .bind .ex x s p => ⟨.bool, match den δ s with
    | ⟨.set κ, S⟩ => ∃ y, Den.mem κ S y ∧ (den (δ.bind x ⟨κ, y⟩) p).holds
    | _ => False⟩
  | .bind .choose x s p => match den δ s with
    | ⟨.set κ, S⟩ => ⟨κ, Den.ofVal κ (δ.choose fun v =>
        ∃ y, Den.mem κ S y ∧ (den (δ.bind x ⟨κ, y⟩) p).holds ∧ Den.Rep κ v y)⟩
    | _ => ⟨.bool, False⟩
  | e@(.bind .fcn x s b) => ⟨.fcn (δ.kind e).elem, (((den δ s).get (.set .atom),
      fun v => (den (δ.bind x ⟨.atom, v⟩) b).get (δ.kind e).elem) :
        (Val → Prop) × (Val → Den (δ.kind e).elem))⟩
  | e@(.bind .recfcn x s b) => ⟨.fcn (δ.kind e).elem, (((den δ s).get (.set .atom),
      D.fix (δ.kind e).elem ((den δ s).get (.set .atom)) fun F v =>
        (den ((δ.bind "$self" ⟨.fcn (δ.kind e).elem, F⟩).bind x ⟨.atom, v⟩) b).get (δ.kind e).elem) :
        (Val → Prop) × (Val → Den (δ.kind e).elem))⟩
  | .op "IF" [p, a, b] => @ite _ (den δ p).holds (Classical.propDecidable _) (den δ a) (den δ b)
  | .letIn x [] d body => den (δ.bind x (den δ d)) body
  | .letIn f ps d body => den (δ.bindOp f fun ds => den (δ.binds (ps.zip ds)) d) body
  | .op o args => δ.op o (dens δ args)
  | .case arms (some o) => denArms δ (den δ o) arms
  | .case arms none => denArms δ ⟨.bool, False⟩ arms
  | _ => ⟨.bool, False⟩
  termination_by structural e => e
noncomputable def dens (δ : DEnv) : List Expr → List D
  | [] => []
  | e :: es => den δ e :: dens δ es
  termination_by structural es => es
noncomputable def denFields (δ : DEnv) : List (String × Expr) → List (Val × D)
  | [] => []
  | (f, e) :: l => (.str f, den δ e) :: denFields δ l
  termination_by structural l => l
/-- `CASE`: the first arm whose guard holds, else `d`, `OTHER`'s. -/
noncomputable def denArms (δ : DEnv) (d : D) : List (Expr × Expr) → D
  | [] => d
  | (p, a) :: l => @ite _ (den δ p).holds (Classical.propDecidable _) (den δ a) (denArms δ d l)
  termination_by structural l => l
noncomputable def denUpdates (δ : DEnv) (d : D) : List (List Expr × Expr) → D
  | [] => d
  | (path, e) :: us => denUpdates δ (d.update (dens δ path) fun old => den (δ.bind "@" old) e) us
  termination_by structural us => us
end

/-! ## Answers, where there are any -/

/-- `r` is `unknown`, or a value `Φ` holds of: never `undef`. -/
def Good {α} (r : M α) (Φ : α → Prop) : Prop := known r → ∃ a, r = .ok a ∧ Φ a

namespace Good
variable {α β : Type} {Φ : α → Prop} {Ψ : β → Prop}

theorem ok {r : M α} (h : Good r Φ) {a} (e : r = .ok a) : Φ a := by
  obtain ⟨b, e', hb⟩ := h (by rw [e]; intro _ h; cases h)
  rw [e] at e'; cases e'; exact hb

theorem cases {r : M α} (h : Good r Φ) : (∃ a, r = .ok a ∧ Φ a) ∨ ∃ why, r = .error (.unknown why) := by
  rcases r with (why | why | why) | a
  · obtain ⟨_, e, _⟩ := h (fun _ h => nomatch h); cases e
  · exact .inr ⟨why, rfl⟩
  · obtain ⟨_, e, _⟩ := h (fun _ h => nomatch h); cases e
  · exact .inl ⟨a, rfl, h.ok rfl⟩

theorem unknown {why} : Good (.error (.unknown why) : M α) Φ := fun k => absurd rfl (k why)

theorem pure {a : α} (h : Φ a) : Good (Pure.pure a : M α) Φ := fun _ => ⟨a, rfl, h⟩

/-- `k σ` where the state is whole (`Ctx.whole`). -/
theorem whole {c : Ctx} {σ why} {k : St → M α} (h : Good (k σ) Φ) : Good (c.whole σ why k) Φ := by
  unfold Ctx.whole
  split
  · exact unknown
  · exact h

theorem imp {r : M α} {Φ' : α → Prop} (h : Good r Φ) (f : ∀ a, Φ a → Φ' a) : Good r Φ' := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact Good.pure (f a ha)
  · exact unknown

theorem and {r : M α} {Φ' : α → Prop} (h : Good r Φ) (h' : Good r Φ') : Good r fun a => Φ a ∧ Φ' a := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact Good.pure ⟨ha, h'.ok rfl⟩
  · exact unknown

theorem bind {m : M α} {f : α → M β} (h : Good m Φ) (hf : ∀ a, Φ a → Good (f a) Ψ) : Good (m >>= f) Ψ := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact hf a ha
  · exact unknown

theorem map {m : M α} {f : α → β} (h : Good m Φ) (hf : ∀ a, Φ a → Ψ (f a)) : Good (f <$> m) Ψ := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact Good.pure (hf a ha)
  · exact unknown
end Good

/-- `anyOf` of results each answering a proposition, where it answers. -/
theorem anyOf_good : ∀ l : List (M Bool × Prop), (∀ p ∈ l, Good p.1 (· = true ↔ p.2)) →
    Good (anyOf (l.map Prod.fst)) (· = true ↔ ∃ p ∈ l, p.2)
  | [], _ => Good.pure (by simp)
  | (r, P) :: l, h => by
    have ih := anyOf_good l fun p hp => h p (.tail _ hp)
    rw [List.map_cons, anyOf_cons]
    rcases (h (r, P) (.head _)).cases with ⟨b, rfl, hb⟩ | ⟨why, rfl⟩
    · cases b
      · exact ih.imp fun a ha => by simp at hb; simp [ha, hb]
      · exact Good.pure (by simp at hb; exact ⟨fun _ => ⟨_, .head _, hb⟩, fun _ => rfl⟩)
    · rcases ih.cases with ⟨a, e, ha⟩ | ⟨why', e⟩
      · rw [e]; cases a
        · exact Good.unknown
        · exact Good.pure (by
            obtain ⟨p, hp, hp2⟩ := ha.1 rfl
            exact ⟨fun _ => ⟨p, .tail _ hp, hp2⟩, fun _ => rfl⟩)
      · rw [e]; exact Good.unknown

/-- An answer of Booleans, passed on as one. -/
theorem soft_good {α} {what} {r : M α} {Φ : α → Prop} (h : Good r Φ) : Good (soft what r) Φ := by
  rcases r with (_ | _ | _) | _ <;> first | exact Good.unknown | exact h | exact fun k => (k _ rfl).elim

theorem openBool_good {α} {r : M α} {Φ : α → Prop} (h : Good r Φ) : Good (openBool r) Φ := by
  rcases r with (_ | _ | _) | _ <;> first | exact Good.unknown | exact h | exact fun k => (k _ rfl).elim

theorem operand_good {o} {r : M Val} {Φ : Val → Prop} (h : Good r Φ) : Good (operand o r) Φ := by
  unfold operand; apply openBool_good; split
  · exact soft_good h
  · exact h

theorem boolean_good {α : Type} {r : M α} {Φ : α → Prop} (h : Good r Φ) : Good (boolean r) Φ := by
  rcases h.cases with ⟨x, rfl, hx⟩ | ⟨why, rfl⟩
  · exact Good.pure hx
  · exact Good.unknown

/-- `strictAll` of results each answering a proposition. -/
theorem strictAll_good : ∀ l : List (M Bool × Prop), (∀ p ∈ l, Good p.1 (· = true ↔ p.2)) →
    Good (strictAll (l.map Prod.fst)) (· = true ↔ ∀ p ∈ l, p.2)
  | [], _ => by simp [strictAll]; exact Good.pure (by simp)
  | (r, P) :: l, h => by
    rw [List.map_cons, strictAll_cons]
    exact (h _ (.head _)).bind fun b hb => (strictAll_good l fun p hp => h p (.tail _ hp)).bind
      fun c hc => Good.pure (by
        simp only [Bool.and_eq_true, hb, hc, List.mem_cons, forall_eq_or_imp])

open Classical in
/-- `allOf`, as `strictAll`. -/
theorem allOf_good (l : List (M Bool × Prop)) (h : ∀ p ∈ l, Good p.1 (· = true ↔ p.2)) :
    Good (allOf (l.map Prod.fst)) (· = true ↔ ∀ p ∈ l, p.2) := by
  unfold allOf
  have := anyOf_good (l.map fun p => ((! ·) <$> p.1, ¬ p.2)) fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (h q hq).map fun b hb => by cases b <;> simp_all
  have e : (l.map Prod.fst).map (fun r => (! ·) <$> r) =
      (l.map fun p => ((! ·) <$> p.1, ¬ p.2)).map Prod.fst := by simp
  rw [e]
  refine this.map fun b hb => ?_
  have key : (∃ p ∈ l.map (fun p => ((! ·) <$> p.1, ¬ p.2)), p.2) ↔ ∃ q ∈ l, ¬ q.2 := by
    simp only [List.mem_map]
    exact ⟨fun ⟨_, ⟨q, hq, e⟩, h⟩ => ⟨q, hq, by subst e; exact h⟩, fun ⟨q, hq, h⟩ => ⟨_, ⟨q, hq, rfl⟩, h⟩⟩
  rw [key] at hb
  cases b <;> simp only [Bool.not_false, Bool.not_true, true_iff, Bool.false_eq_true, false_iff] at hb ⊢
  · intro q hq; exact Classical.byContradiction fun h => hb ⟨q, hq, h⟩
  · obtain ⟨q, hq, h⟩ := hb; exact fun h' => h (h' q hq)

theorem filterAuxM_good {p : Val → M Bool} {Q : Val → Prop} : ∀ (l acc : List Val),
    (∀ v ∈ l, Good (p v) (· = true ↔ Q v)) →
    Good (List.filterAuxM p l acc) (fun r => ∀ v, v ∈ r ↔ v ∈ acc ∨ (v ∈ l ∧ Q v))
  | [], acc, _ => Good.pure (by simp)
  | a :: l, acc, h => by
    simp only [List.filterAuxM]
    refine (h a (.head _)).bind fun b hb => (filterAuxM_good l _ fun v hv => h v (.tail _ hv)).imp
      fun r hr v => ?_
    rw [hr v]
    cases b <;> by_cases e : v = a <;> simp_all

/-- `filterM`, with what each element answered. -/
theorem filterAuxM_split {p : Val → M Bool} {Φ : Val → Bool → Prop} : ∀ (l acc : List Val),
    (∀ v ∈ l, Good (p v) (Φ v)) →
    Good (List.filterAuxM p l acc) (fun r => (∀ v ∈ r, v ∈ acc ∨ (v ∈ l ∧ Φ v true)) ∧
      (∀ v ∈ acc, v ∈ r) ∧ ∀ v ∈ l, v ∈ r ∨ Φ v false)
  | [], acc, _ => Good.pure ⟨fun _ h => .inl h, fun _ h => h, fun _ h => nomatch h⟩
  | a :: l, acc, h => by
    simp only [List.filterAuxM]
    refine (h a (.head _)).bind fun b hb => (filterAuxM_split l _ fun v hv => h v (.tail _ hv)).imp
      fun r ⟨r1, r2, r3⟩ => ⟨fun v hv => ?_, fun v hv => r2 v (by cases b <;> simp [hv]), fun v hv => ?_⟩
    · rcases r1 v hv with h' | ⟨hl, hΦ⟩
      · cases b
        · exact .inl (by simpa using h')
        · simp only [Bool.cond_true, List.mem_cons] at h'
          rcases h' with rfl | h'
          · exact .inr ⟨.head _, hb⟩
          · exact .inl h'
      · exact .inr ⟨.tail _ hl, hΦ⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · cases b
        · exact .inr hb
        · exact .inl (r2 _ (by simp))
      · exact r3 v hv

theorem filterM_split {p : Val → M Bool} {Φ : Val → Bool → Prop} {l : List Val}
    (h : ∀ v ∈ l, Good (p v) (Φ v)) :
    Good (l.filterM p) (fun r => (∀ v ∈ r, v ∈ l ∧ Φ v true) ∧ ∀ v ∈ l, v ∈ r ∨ Φ v false) := by
  unfold List.filterM
  exact (filterAuxM_split l [] h).bind fun r ⟨r1, _, r3⟩ => Good.pure
    ⟨fun v hv => (r1 v (List.mem_reverse.1 hv)).resolve_left List.not_mem_nil,
     fun v hv => (r3 v hv).imp_left List.mem_reverse.2⟩

/-- `a && b`, each where it answers, where it answers. -/
theorem and_ok {a b : M Bool} {A B : Prop} (ha : Good a (· = true ↔ A)) (hb : A → Good b (· = true ↔ B))
    (hk : known (do pure ((← a) && (← b)) : M Bool)) : (do pure ((← a) && (← b)) : M Bool) = .ok true ↔ A ∧ B := by
  have known_of : ∀ {e : Err}, (∀ why, (Except.error e : M Bool) ≠ .error (.unknown why)) → ∀ {Φ},
      Good (Except.error e : M Bool) Φ → False := fun he _ h => by obtain ⟨_, h, _⟩ := h he; cases h
  cases a with
  | error e => exact (known_of (fun why h => hk why (by cases h; rfl)) ha).elim
  | ok x =>
    obtain ⟨_, h, hx⟩ := ha fun _ h => by cases h
    cases h
    cases x
    · have nA : ¬ A := fun h => by simp at hx; exact hx h
      refine ⟨fun h => ?_, fun h => absurd h.1 nA⟩
      cases b <;> simp [bind, Except.bind, pure, Except.pure] at h
    · have hA := hx.1 rfl
      cases b with
      | error e => exact (known_of (fun why h => hk why (by cases h; rfl)) (hb hA)).elim
      | ok t =>
        obtain ⟨_, h, ht⟩ := hb hA fun _ h => by cases h
        cases h
        simp only [bind, Except.bind, pure, Except.pure, Bool.true_and, Except.ok.injEq]
        exact ht.trans ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩

theorem filterM_good {p : Val → M Bool} {Q : Val → Prop} {l : List Val}
    (h : ∀ v ∈ l, Good (p v) (· = true ↔ Q v)) :
    Good (l.filterM p) (fun r => ∀ v, v ∈ r ↔ v ∈ l ∧ Q v) := by
  unfold List.filterM
  exact (filterAuxM_good l [] h).bind fun r hr => Good.pure fun v => by simp [hr v]

/-- `vs` are values of `l`, one by one. -/
def Zip {α β : Type} (Φ : α → β → Prop) (l : List α) (vs : List β) : Prop :=
  vs.length = l.length ∧ ∀ p ∈ l.zip vs, Φ p.1 p.2

theorem mem_zip_left {α β : Type} : ∀ {l : List α} {l' : List β}, l'.length = l.length →
    ∀ {a}, a ∈ l → ∃ b, (a, b) ∈ l.zip l'
  | [], _, _, _, h => by cases h
  | _ :: _, [], e, _, _ => by cases e
  | a' :: l, b' :: l', e, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b', .head _⟩
    · obtain ⟨b, hb⟩ := mem_zip_left (by simpa using e) h; exact ⟨b, .tail _ hb⟩

theorem mem_zip_right {α β : Type} : ∀ {l : List α} {l' : List β}, l'.length = l.length →
    ∀ {b}, b ∈ l' → ∃ a, (a, b) ∈ l.zip l'
  | _, [], _, _, h => by cases h
  | [], _ :: _, e, _, _ => by cases e
  | a' :: l, b' :: l', e, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a', .head _⟩
    · obtain ⟨a, ha⟩ := mem_zip_right (by simpa using e) h; exact ⟨a, .tail _ ha⟩

/-- Through a list in the middle. -/
theorem mem_zip3 {α β γ : Type} : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, l₂.length = l₁.length →
    l₃.length = l₂.length → ∀ {a c}, (a, c) ∈ l₁.zip l₃ → ∃ b, (a, b) ∈ l₁.zip l₂ ∧ (b, c) ∈ l₂.zip l₃
  | [], _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, e, _, _, _, _ => by cases e
  | _ :: _, _ :: _, [], _, e, _, _, _ => by cases e
  | a' :: l₁, b' :: l₂, c' :: l₃, e₁, e₂, a, c, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨b', .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨b, h1, h2⟩ := mem_zip3 (by simpa using e₁) (by simpa using e₂) h
      exact ⟨b, .inr h1, .inr h2⟩

theorem Zip.left {α β : Type} {Φ : α → β → Prop} {l vs} (h : Zip Φ l vs) : ∀ a ∈ l, ∃ b ∈ vs, Φ a b :=
  fun _ ha => let ⟨b, hb⟩ := mem_zip_left h.1 ha; ⟨b, (List.of_mem_zip hb).2, h.2 _ hb⟩

theorem Zip.right {α β : Type} {Φ : α → β → Prop} {l vs} (h : Zip Φ l vs) : ∀ b ∈ vs, ∃ a ∈ l, Φ a b :=
  fun _ hb => let ⟨a, ha⟩ := mem_zip_right h.1 hb; ⟨a, (List.of_mem_zip ha).1, h.2 _ ha⟩

theorem Zip.map {α β γ : Type} {Φ : α → β → Prop} {f : α → γ} {g : β → γ} (hk : ∀ a b, Φ a b → g b = f a) :
    ∀ {l vs}, Zip Φ l vs → vs.map g = l.map f
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h.1
  | _ :: _, [], h => by cases h.1
  | a :: l, b :: vs, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hk a b (h.2 _ (.head _)), Zip.map hk ⟨by simpa using h.1, fun p hp => h.2 p (.tail _ hp)⟩⟩

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.pairwise_map.2 (h.imp fun hne e => hne (hf _ _ e))

theorem mapM_good {α β : Type} {f : α → M β} {Φ : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, Good (f a) (Φ a)) →
    Good (l.mapM f) (Zip Φ l)
  | [], _ => by rw [List.mapM_nil]; exact Good.pure ⟨rfl, by simp⟩
  | a :: l, h => by
    rw [List.mapM_cons]
    refine (h a (.head _)).bind fun b hb => (mapM_good fun a' ha' => h a' (.tail _ ha')).bind
      fun bs ⟨e, hz⟩ => Good.pure ⟨by simp [e], fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hb
    · exact hz p hp

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- `=` with an atom, at any depth, where it answers. -/
theorem eq_good (k) {u : Val} (hu : u.atom) (v) :
    Good ((tie (.classical χ) w k).eq v u) (· = true ↔ v = u) := by
  cases k with
  | zero => exact Good.unknown
  | succ i =>
    rw [tie_eq]
    obtain ⟨b, hb⟩ := equal_atom_ok (tie (.classical χ) w i) (tie_O ..) hu v
    have hO : (tie (.classical χ) w i).O.Apart := by rw [tie_O]; exact apart_classical χ
    have := equal_atom _ hO hu v
    rw [hb] at this ⊢
    exact Good.pure (by simpa using this)

/-- No two elements of `l` are `E` as `F` has them, for any denotations. -/
def Apart {α : Type} (F : α → Val → Prop) (E : α → α → Prop) (l : List Val) : Prop :=
  ∀ p ∈ pairs l, ∀ a a', F a p.1 → F a' p.2 → ¬ E a a'

/-- Whether each element of `l` differs from the others, at depth `k`,
where `=` answers `E` as `F` says. -/
theorem apart_good (k) {α : Type} {F : α → Val → Prop} {E : α → α → Prop}
    (heq : ∀ a a' u v, F a u → F a' v → Good ((tie (.classical χ) w k).eq u v) (· = true ↔ E a a'))
    {l : List Val} (wl : ∀ u ∈ l, ∃ a, F a u) :
    Good (allOf ((pairs l).map fun (u, v) => (! ·) <$> (tie (.classical χ) w k).eq u v))
      (· = true ↔ Apart F E l) := by
  have term : ∀ p ∈ pairs l, Good ((! ·) <$> (tie (.classical χ) w k).eq p.1 p.2)
      (· = true ↔ ∀ a a', F a p.1 → F a' p.2 → ¬ E a a') := by
    intro p hp kn
    obtain ⟨a0, f0⟩ := wl p.1 (mem_pairs hp).1
    obtain ⟨a1, f1⟩ := wl p.2 (mem_pairs hp).2
    have kn' : known ((tie (.classical χ) w k).eq p.1 p.2) := by
      intro why h; apply kn why; rw [h]; rfl
    obtain ⟨b, e, hb⟩ := heq a0 a1 _ _ f0 f1 kn'
    refine ⟨!b, by rw [e]; rfl, ⟨fun hn a a' fa fa' he => ?_, fun h => ?_⟩⟩
    · have := ((heq a a' _ _ fa fa').ok e).2 he; simp [this] at hn
    · cases b
      · rfl
      · exact absurd (hb.1 rfl) (h a0 a1 f0 f1)
  let L := (pairs l).map fun p => ((! ·) <$> (tie (.classical χ) w k).eq p.1 p.2,
    ∀ a a', F a p.1 → F a' p.2 → ¬ E a a')
  have := allOf_good L fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact term p hp
  have eL : L.map Prod.fst = (pairs l).map fun (u, v) => (! ·) <$> (tie (.classical χ) w k).eq u v := by
    simp only [L, List.map_map]; exact List.map_congr_left fun ⟨_, _⟩ _ => rfl
  rw [eL] at this
  refine this.imp fun b hb => hb.trans ⟨fun h p hp => h _ (List.mem_map_of_mem hp), fun h q hq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact h p hp

/-- The sizes `S = T` compares sets of `x` and `y` by: `FALSE` only where
both are no longer than their members, each element apart from the
others, with nothing kept unevaluated, and of different lengths. -/
theorem sizes_good (k) {α : Type} {F : α → Val → Prop} {E : α → α → Prop}
    (heq : ∀ a a' u v, F a u → F a' v → Good ((tie (.classical χ) w k).eq u v) (· = true ↔ E a a'))
    {x y : List Val} (wx : ∀ u ∈ x, ∃ a, F a u) (wy : ∀ u ∈ y, ∃ a, F a u) :
    Good (if x.length == y.length || !(x.all Val.ground && y.all Val.ground) then pure true else do
      if ← allOf ((pairs x).map fun (u, v) => (! ·) <$> (tie (.classical χ) w k).eq u v)
      then (! ·) <$> allOf ((pairs y).map fun (u, v) => (! ·) <$> (tie (.classical χ) w k).eq u v)
      else pure true : M Bool)
      (· = true ↔ ((x.length == y.length || !(x.all Val.ground && y.all Val.ground)) = true ∨
        ¬ (Apart F E x ∧ Apart F E y))) := by
  split
  · rename_i h; exact Good.pure (iff_of_true rfl (.inl h))
  · rename_i h
    refine (apart_good k heq wx).bind fun dx hdx => ?_
    cases dx
    · exact Good.pure (iff_of_true rfl (.inr fun ⟨ax, _⟩ => absurd (hdx.2 ax) (by simp)))
    · simp only [ite_true]
      have ax := hdx.1 rfl
      exact (apart_good k heq wy).map fun dy hdy => by
        cases dy
        · exact iff_of_true rfl (.inr fun ⟨_, ay⟩ => absurd (hdy.2 ay) (by simp))
        · exact iff_of_false (by simp) (by rintro (h' | h'); exact h h'; exact h' ⟨ax, hdy.1 rfl⟩)

theorem anyOf_eq_good (k) {l : List Val} (hl : ∀ u ∈ l, u.atom) (v) :
    Good (anyOf (l.map ((tie (.classical χ) w k).eq v))) (· = true ↔ v ∈ l) := by
  have := anyOf_good (l.map fun u => ((tie (.classical χ) w k).eq v u, v = u)) fun p hp => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    exact eq_good k (hl u hu) v
  have e : (l.map fun u => ((tie (.classical χ) w k).eq v u, v = u)).map Prod.fst =
      l.map ((tie (.classical χ) w k).eq v) := by simp
  rw [e] at this
  refine this.imp fun b hb => hb.trans ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ⟨_, List.mem_map.2 ⟨v, h, rfl⟩, rfl⟩⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
  exact (show v = u from h) ▸ hu

/-- `mkSet` of atoms, where it answers, enumerates them. -/
theorem mkSet_good (k) {vs : List Val} (hv : ∀ u ∈ vs, u.atom) :
    Good ((tie (.classical χ) w k).mkSet vs) (fun R => ∃ z, R = .set z ∧ ∀ v, v ∈ z ↔ v ∈ vs) := by
  unfold Ctx.mkSet Ctx.distinct
  split
  · exact Good.unknown
  have : ∀ (vs out : List Val), (∀ u ∈ vs, u.atom) → (∀ u ∈ out, u.atom) →
      Good (vs.foldlM (fun out v => do
        pure (if ← settle (anyOf (out.map ((tie (.classical χ) w k).eq v))) then out else out ++ [v])) out)
        (fun r => ∀ v, v ∈ r ↔ v ∈ out ∨ v ∈ vs) := by
    intro vs
    induction vs with
    | nil => intro out _ _; exact Good.pure (by simp)
    | cons a vs ih =>
      intro out hv ho
      rw [List.foldlM_cons]
      refine Good.bind (Φ := fun r : List Val => (∀ u ∈ r, u.atom) ∧ ∀ v, v ∈ r ↔ v ∈ out ∨ v = a)
        ((soft_good (anyOf_eq_good k ho a)).bind fun b hb => Good.pure ?_) fun r ⟨hr, hm⟩ =>
          (ih r (fun u hu => hv u (.tail _ hu)) hr).imp fun r' h' v => by
            rw [h', hm]; simp [or_assoc]
      cases b
      · refine ⟨fun u hu => ?_, fun v => by simp⟩
        rcases List.mem_append.1 hu with h | h
        · exact ho u h
        · rw [List.mem_singleton.1 h]; exact hv a (.head _)
      · exact ⟨ho, fun v => ⟨.inl, fun h => h.elim id fun e => e ▸ hb.1 rfl⟩⟩
  exact (this vs [] hv (by simp)).map fun r hr => ⟨r, rfl, fun v => by simp [hr v]⟩

open Classical in
/-- The classical `\A` over a set kept unevaluated, where it answers. -/
theorem classical_all_good {mem p : Val → M Bool} {P Q : Val → Prop}
    (hm : ∀ v, Good (mem v) (· = true ↔ P v)) (hp : ∀ v, P v → Good (p v) (· = true ↔ Q v)) :
    Good ((Oracle.classical χ).all mem p) (· = true ↔ ∀ v, P v → Q v) := by
  simp only [Oracle.classical]
  split
  · rename_i hc
    obtain ⟨hd, hk⟩ := hc
    have hmem : ∀ v, mem v = .ok true ↔ P v := fun v => by
      obtain ⟨a, e, ha⟩ := hm v (hd v); rw [e, ← ha]; simp
    have hpv : ∀ v, P v → ∃ b, p v = .ok b ∧ (b = true ↔ Q v) := fun v hv =>
      hp v hv (hk v ((hmem v).2 hv))
    split
    · rename_i hf
      obtain ⟨v, hv, e⟩ := hf
      obtain ⟨b, e', hb⟩ := hpv v ((hmem v).1 hv)
      rw [e] at e'; cases e'
      refine Good.pure ?_
      simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨v, (hmem v).1 hv, fun hq => absurd (hb.2 hq) (by decide)⟩
    · rename_i hf
      split
      · rename_i ht
        refine Good.pure ?_
        simp only [true_iff]
        intro v hv
        obtain ⟨b, e, hb⟩ := hpv v hv
        rw [ht v ((hmem v).2 hv)] at e; cases e; exact hb.1 rfl
      · rename_i hn
        exact absurd (fun v e => by
          obtain ⟨b, e', -⟩ := hpv v ((hmem v).1 e)
          cases b
          · exact absurd ⟨v, e, e'⟩ hf
          · exact e') hn
  · exact Good.unknown

open Classical in
/-- The classical `=` of sets, one kept unevaluated, where it answers. -/
theorem classical_same_good {a b : Val → M Bool} {P Q : Val → Prop}
    (ha : ∀ v, Good (a v) (· = true ↔ P v)) (hb : ∀ v, Good (b v) (· = true ↔ Q v)) :
    Good ((Oracle.classical χ).same a b) (· = true ↔ ∀ v, P v ↔ Q v) := by
  simp only [Oracle.classical]
  split
  · rename_i hc
    obtain ⟨hda, hdb⟩ := hc
    have h1 : ∀ v, a v = .ok true ↔ P v := fun v => by
      obtain ⟨x, e, hx⟩ := ha v (hda v); rw [e, ← hx]; simp
    have h2 : ∀ v, b v = .ok true ↔ Q v := fun v => by
      obtain ⟨x, e, hx⟩ := hb v (hdb v); rw [e, ← hx]; simp
    exact Good.pure (by simp only [decide_eq_true_eq, h1, h2])
  · exact Good.unknown

end

/-! ## Sets of atoms -/

section
variable {χ : (Val → Prop) → Val} {w : World}

variable (χ w) in
/-- `S` is a set of atoms, those `P` holds of: enumerated, its elements
are they; and membership in it, at each depth up to `N`, is `unknown`
or answers by `P`. -/
def Atoms (N : Nat) (S : Val) (P : Val → Prop) : Prop :=
  S.isSet ∧ (∀ s, S = .lazy s → s.infinite = false) ∧ (∀ v, P v → v.atom) ∧
    (∀ l, S = .set l → ∀ v, v ∈ l ↔ P v) ∧
    ∀ k ≤ N, ∀ v, Good ((tie (.classical χ) w k).mem v S) (· = true ↔ P v)

theorem Atoms.mem {N S P} (h : Atoms χ w N S P) {k} (hk : k ≤ N) (v) :
    Good ((tie (.classical χ) w k).mem v S) (· = true ↔ P v) := h.2.2.2.2 k hk v

theorem Atoms.mono {N' S P} (h : Atoms χ w N S P) (hN : N' ≤ N) : Atoms χ w N' S P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k hk => h.2.2.2.2 k (Nat.le_trans hk hN)⟩

theorem Atoms.isSet {S P} (h : Atoms χ w N S P) : S.isSet := h.1

theorem Atoms.congr {S P P'} (h : Atoms χ w N S P) (e : ∀ v, P v ↔ P' v) : Atoms χ w N S P' := by
  have : P = P' := funext fun v => propext (e v)
  exact this ▸ h

/-- An enumerated set of atoms. -/
theorem atoms_set {l : List Val} {P : Val → Prop} (hP : ∀ v, P v → v.atom) (hl : ∀ v, v ∈ l ↔ P v) :
    Atoms χ w N (.set l) P := by
  refine ⟨rfl, (fun _ h => nomatch h), hP, (fun _ h => by cases h; exact hl), fun k hk v => ?_⟩
  cases k with
  | zero => exact Good.unknown
  | succ j =>
    rw [tie_mem]; unfold Ctx.member
    exact (anyOf_eq_good j (fun u hu => hP u ((hl u).1 hu)) v).imp fun b hb => hb.trans (hl v)

/-- `A \cup B` kept unevaluated. -/
theorem atoms_cup {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Atoms χ w N (.lazy (.cup A B)) fun v => P v ∨ Q v := by
  refine ⟨rfl, ?_, fun v h => h.elim (hA.2.2.1 v) (hB.2.2.1 v), (fun _ h => nomatch h), fun k hk v => ?_⟩
  · rintro _ ⟨⟩
    have := hA.2.1; have := hB.2.1; have := hA.1; have := hB.1
    cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
  · cases k with
    | zero => exact Good.unknown
    | succ j =>
      have := anyOf_good [((tie (.classical χ) w j).mem v A, P v), ((tie (.classical χ) w j).mem v B, Q v)]
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨hA.mem (by omega) v, hB.mem (by omega) v⟩)
      exact this.imp fun b hb => by simpa using hb

/-- `A \ B` kept unevaluated. -/
theorem atoms_diff {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Atoms χ w N (.lazy (.diff A B)) fun v => P v ∧ ¬ Q v := by
  refine ⟨rfl, ?_, fun v h => hA.2.2.1 v h.1, (fun _ h => nomatch h), fun k hk v => ?_⟩
  · rintro _ ⟨⟩
    have := hA.2.1; have := hA.1
    cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
  · cases k with
    | zero => exact Good.unknown
    | succ j =>
      change Good (do pure ((← _) && !(← _)) : M Bool) _
      exact (hA.mem (by omega) v).bind fun a ha => (hB.mem (by omega) v).bind fun c hc => Good.pure (by
        show _ ↔ P v ∧ ¬ Q v
        rw [← ha, ← hc]; cases a <;> cases c <;> simp)

/-- Enumerating a sublist of atoms. -/
theorem atoms_mkSet {k vs P} (hP : ∀ v, P v → v.atom) (hv : ∀ v, v ∈ vs ↔ P v) :
    Good ((tie (.classical χ) w k).mkSet vs) (Atoms χ w N · P) :=
  (mkSet_good k fun u hu => hP u ((hv u).1 hu)).imp fun _ ⟨_, e, hz⟩ =>
    e ▸ atoms_set hP fun v => (hz v).trans (hv v)

theorem strict2_cup (k) {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\cup" A B) (Atoms χ w N · fun v => P v ∨ Q v) := by
  simp only [Ctx.strict2]
  split
  · exact atoms_mkSet (fun v h => h.elim (hA.2.2.1 v) (hB.2.2.1 v))
      (fun v => by rw [List.mem_append, hA.2.2.2.1 _ rfl, hB.2.2.2.1 _ rfl])
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure (atoms_cup hA hB)

theorem strict2_diff (k) (hk : k ≤ N) {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\" A B) (Atoms χ w N · fun v => P v ∧ ¬ Q v) := by
  simp only [Ctx.strict2]
  split
  · simp only [hB.isSet, Bool.not_true, Bool.false_eq_true, ite_false]
    refine (filterM_good (Q := fun v => ¬ Q v) fun v _ => (hB.mem hk v).map fun b hb => ?_).bind
      fun r hr => atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hA.2.2.2.1 _ rfl]
    cases b <;> simp_all
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure (atoms_diff hA hB)

theorem strict2_cap (k) (hk : k ≤ N) {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\cap" A B) (Atoms χ w N · fun v => P v ∧ Q v) := by
  simp only [Ctx.strict2]
  split
  · exact (filterM_good fun v _ => hB.mem hk v).bind fun r hr =>
      atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hA.2.2.2.1 _ rfl]
  · exact (filterM_good fun v _ => hA.mem hk v).bind fun r hr =>
      atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hB.2.2.2.1 _ rfl, and_comm]
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure ((atoms_diff hA (atoms_diff hA hB)).congr fun v => by
      constructor
      · rintro ⟨p, h⟩; exact ⟨p, Classical.byContradiction fun q => h ⟨p, q⟩⟩
      · rintro ⟨p, q⟩; exact ⟨p, fun h => h.2 q⟩)

/-- `S = T` of sets of atoms, where it answers. -/
theorem equal_good (k) (hk : k ≤ N) {S T P Q} (hS : Atoms χ w N S P) (hT : Atoms χ w N T Q) :
    Good ((tie (.classical χ) w k).equal S T) (· = true ↔ ∀ v, P v ↔ Q v) := by
  have hO : (tie (.classical χ) w k).O = .classical χ := tie_O ..
  have same : Good ((tie (.classical χ) w k).O.same ((tie (.classical χ) w k).mem · S)
      ((tie (.classical χ) w k).mem · T)) (· = true ↔ ∀ v, P v ↔ Q v) := by
    rw [hO]; exact classical_same_good (hS.mem hk) (hT.mem hk)
  unfold Ctx.equal
  split
  case h_5 x y =>
    simp only [allOfLazy_eq, List.map_append, List.map_map, Function.comp_def]
    have hx := hS.2.2.2.1 x rfl
    have hy := hT.2.2.2.1 y rfl
    have ax : ∀ u ∈ x, u.atom := fun u hu => hS.2.2.1 u ((hx u).1 hu)
    have ay : ∀ u ∈ y, u.atom := fun u hu => hT.2.2.1 u ((hy u).1 hu)
    -- `=` between atoms answers whether they are the same
    have heq : ∀ (a a' : Val) u v, (u.atom ∧ a = u) → (v.atom ∧ a' = v) →
        Good ((tie (.classical χ) w k).eq u v) (· = true ↔ a = a') := by
      rintro a a' u v ⟨-, rfl⟩ ⟨hv, rfl⟩; exact eq_good k hv a
    have := allOf_good (((if x.length == y.length || !(x.all Val.ground && y.all Val.ground) then pure true else do
        if ← allOf ((pairs x).map fun (u, v) => (! ·) <$> (tie (.classical χ) w k).eq u v)
        then (! ·) <$> allOf ((pairs y).map fun (u, v) => (! ·) <$> (tie (.classical χ) w k).eq u v)
        else pure true : M Bool),
        ((x.length == y.length || !(x.all Val.ground && y.all Val.ground)) = true ∨
          ¬ (Apart (fun (a : Val) u => u.atom ∧ a = u) Eq x ∧ Apart (fun (a : Val) u => u.atom ∧ a = u) Eq y))) ::
        ((x.map fun u => ((tie (.classical χ) w k).mem u (.set y), Q u)) ++
        (y.map fun u => ((tie (.classical χ) w k).mem u (.set x), P u)))) (by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact sizes_good k heq (fun u hu => ⟨u, ax u hu, rfl⟩) (fun u hu => ⟨u, ay u hu, rfl⟩)
      rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      · exact hT.mem hk u
      · exact hS.mem hk u)
    simp only [List.map_cons, List.map_append, List.map_map] at this
    refine this.imp fun b hb => hb.trans ⟨fun h v => ?_, fun h p hp => ?_⟩
    · rw [← hx, ← hy]
      exact ⟨fun hv => (hy v).2 (h _ (.tail _ (List.mem_append_left _ (List.mem_map.2 ⟨v, hv, rfl⟩)))),
        fun hv => (hx v).2 (h _ (.tail _ (List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩))))⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · -- the same atoms: as many of them, where each is once
        by_cases hl : x.length = y.length
        · exact .inl (by simp [hl])
        refine .inr fun ⟨px, py⟩ => hl ?_
        have nodup : ∀ {l : List Val}, (∀ u ∈ l, u.atom) →
            Apart (fun (a : Val) u => u.atom ∧ a = u) Eq l → l.Nodup := fun al pl =>
          pairwise_of_pairs fun p hp e =>
            pl p hp p.1 p.2 ⟨al _ (mem_pairs hp).1, rfl⟩ ⟨al _ (mem_pairs hp).2, rfl⟩ e
        exact ((List.perm_ext_iff_of_nodup (nodup ax px) (nodup ay py)).2 fun v => by
          rw [hx, hy]; exact h v).length_eq
      rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      · exact (h u).1 ((hx u).1 hu)
      · exact (h u).2 ((hy u).1 hu)
  case h_7 =>
    simp only [isFcn_of_isSet hS.isSet, Bool.false_and, hS.isSet, hT.isSet, Bool.and_self, ite_true,
      Bool.false_eq_true, ite_false]
    split
    · rw [hS.2.1 _ rfl]; exact same
    · rw [hT.2.1 _ rfl]; exact same
    · exact same
  all_goals exact absurd hS.isSet (by simp [Val.isSet])

end

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- `\A v \in S : p v` over a set of atoms, where it answers. -/
theorem all_good (k) (hk : k ≤ N) {S P} (hS : Atoms χ w N S P) {p : Val → M Bool} {Q : Val → Prop}
    (hp : ∀ v, P v → Good (p v) (· = true ↔ Q v)) :
    Good ((tie (.classical χ) w k).all S p) (· = true ↔ ∀ v, P v → Q v) := by
  unfold Ctx.all
  split
  case h_1 l =>
    have hl := hS.2.2.2.1 l rfl
    have := strictAll_good (l.map fun v => (p v, Q v)) fun q hq => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq; exact hp v ((hl v).1 hv)
    have e : (l.map fun v => (p v, Q v)).map Prod.fst = l.map p := by simp
    rw [e] at this
    exact this.imp fun b hb => hb.trans ⟨fun h v hv => h _ (List.mem_map.2 ⟨v, (hl v).2 hv, rfl⟩),
      fun h q hq => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq; exact h v ((hl v).1 hv)⟩
  all_goals first
    | (rw [tie_O]; exact classical_all_good (hS.mem hk) hp)
    | exact absurd hS.isSet (by simp [Val.isSet])

/-- `{x \in S : p}` kept unevaluated. -/
theorem atoms_filter {S P x p ρ σ} {Q : Val → Prop} (hS : Atoms χ w N S P)
    (hp : ∀ v, P v → ∀ k < N, Good ((tie (.classical χ) w k).ev σ ((x, .val v) :: ρ) p >>= asBool)
      (· = true ↔ Q v)) :
    Atoms χ w N (.lazy (.filter S x p ρ σ)) fun v => P v ∧ Q v := by
  refine ⟨rfl, (fun _ h => by cases h; rfl), fun v h => hS.2.2.1 v h.1, (fun _ h => nomatch h),
    fun k hk v => ?_⟩
  cases k with
  | zero => exact Good.unknown
  | succ j =>
    rw [tie_mem]; unfold Ctx.member
    refine (hS.mem (by omega) v).bind fun b hb => ?_
    cases b
    · exact Good.pure (by simp only [Bool.false_eq_true, false_iff] at hb ⊢; exact fun h => hb h.1)
    · exact (hp v (hb.1 rfl) j (by omega)).imp fun c hc => hc.trans ⟨fun q => ⟨hb.1 rfl, q⟩, And.right⟩

theorem canon_atom {a : Val} (h : a.atom) : a.canon = a := by
  cases a <;> simp_all [Val.atom] <;> unfold Val.canon <;> rfl

theorem ground_atom {a : Val} (h : a.atom) : a.ground := by
  cases a <;> simp_all [Val.atom] <;> unfold Val.ground <;> rfl

theorem mem_canon_atoms {l : List Val} (hl : ∀ u ∈ l, u.atom) (v) :
    v ∈ sortBy Val.code (l.attach.map fun ⟨a, _⟩ => a.canon) ↔ v ∈ l := by
  have hm : ∀ v, v ∈ l.attach.map (fun ⟨a, _⟩ => a.canon) ↔ v ∈ l := fun v => by
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, e⟩ => by rw [← e, canon_atom (hl a ha)]; exact ha, fun hv => ⟨v, hv, canon_atom (hl v hv)⟩⟩
  refine ⟨fun hv => (hm v).1 (mem_sortBy _ hv), fun hv => ?_⟩
  obtain ⟨b, hb, e⟩ := sortBy_complete Val.code ((hm v).2 hv)
  have hb' := (hm b).1 (mem_sortBy _ hb)
  rwa [code_inj (ground_atom (hl b hb')) (ground_atom (hl v hv)) e] at hb

/-- The evaluator puts a value in order: still the same set of atoms. -/
theorem Atoms.canon {S P} (h : Atoms χ w N S P) : Atoms χ w N S.canon P := by
  cases S with
  | set l =>
    rw [canon_set]
    have hl := h.2.2.2.1 l rfl
    have ha : ∀ u ∈ l, u.atom := fun u hu => h.2.2.1 u ((hl u).1 hu)
    exact atoms_set h.2.2.1 fun v => by rw [mem_canon_atoms ha, hl]
  | lazy s => unfold Val.canon; exact h
  | _ => cases h.1

theorem force_pure (c : Ctx) {v : Val} (h : v.atom ∨ v.isSet) : c.force v = pure v := by
  unfold Ctx.force; split
  · rcases h with h | h <;> simp [Val.isSet, Val.atom] at h
  · rfl

/-! ## Functions from atoms -/

theorem lookupIn_good (k) {a : Val} : ∀ {g : List (Val × Val)}, (∀ p ∈ g, p.1.atom) →
    a ∈ g.map Prod.fst → Good ((tie (.classical χ) w k).lookupIn a g) fun R => (a, R) ∈ g
  | [], _, h => by cases h
  | (u, v) :: g, hg, h => by
    unfold Ctx.lookupIn
    refine (eq_good k (hg _ (.head _)) a).bind fun b hb => ?_
    cases b
    · have hne : a ≠ u := fun e => by simp only [Bool.false_eq_true, false_iff] at hb; exact hb e
      have h' : a ∈ g.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h; exact h.resolve_left hne
      exact (lookupIn_good k (fun p hp => hg p (.tail _ hp)) h').imp fun R hR => .tail _ hR
    · obtain rfl := hb.1 rfl
      exact Good.pure (.head _)

/-- Folding a list onto the end of another, a step at a time. -/
theorem foldlM_append {α : Type} {f : List α → α → M (List α)} {I : List α → Prop}
    (hf : ∀ out p rest, I (out ++ p :: rest) → Good (f out p) (· = out ++ [p])) :
    ∀ (g out : List α), I (out ++ g) → Good (g.foldlM f out) (· = out ++ g)
  | [], out, _ => Good.pure (by simp)
  | p :: g, out, hI => by
    rw [List.foldlM_cons]
    refine (hf out p g hI).bind fun out' e => ?_
    subst e
    exact (foldlM_append hf g (out ++ [p]) (by simpa using hI)).imp fun r e => by simp [e]

/-- `mkFcn` of pairs with distinct atoms as keys, where it answers. -/
theorem mkFcn_good (k) {g : List (Val × Val)} (ha : ∀ p ∈ g, p.1.atom) (hn : (g.map Prod.fst).Nodup) :
    Good ((tie (.classical χ) w k).mkFcn g) (· = .fcn g) := by
  unfold Ctx.mkFcn
  refine (foldlM_append (I := fun l => (∀ p ∈ l, p.1.atom) ∧ (l.map Prod.fst).Nodup) ?_ g []
    ⟨by simpa using ha, by simpa using hn⟩).map fun _ e => by simp [e]
  rintro out ⟨u, v⟩ rest ⟨ha', hn'⟩
  have hu : u ∉ out.map Prod.fst := by
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn'
    exact fun h => hn'.2.2 _ h _ (.head _) rfl
  have e : (out.map fun (p : Val × Val) => match p with | (k', _) => (tie (.classical χ) w k).eq u k') =
      (out.map Prod.fst).map ((tie (.classical χ) w k).eq u) := by
    rw [List.map_map]; rfl
  simp only [e]
  refine (anyOf_eq_good k (fun x hx => ?_) u).bind fun b hb => ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ha' p (List.mem_append_left _ hp)
  · cases b
    · exact Good.pure rfl
    · exact absurd (hb.1 rfl) hu

/-- Pairs of each element and its image. -/
theorem mapM_pairs {f : Val → M Val} {Φ : Val → Val → Prop} : ∀ {l : List Val}, (∀ v ∈ l, Good (f v) (Φ v)) →
    Good (l.mapM fun v => do pure (v, ← f v)) fun g => g.map Prod.fst = l ∧ ∀ p ∈ g, Φ p.1 p.2
  | [], _ => Good.pure ⟨rfl, fun _ h => nomatch h⟩
  | v :: l, h => by
    rw [List.mapM_cons]
    simp only [bind_assoc, pure_bind]
    refine (h v (.head _)).bind fun R hR => (mapM_pairs fun u hu => h u (.tail _ hu)).bind
      fun g ⟨e, hg⟩ => Good.pure ⟨by simp [e], fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hR
    · exact hg p hp

variable (χ w) in
/-- `F` is a function on the atoms `P` holds of, mapping each `a` to a
value related to `G a`: enumerated, its pairs are such (`V`), each key
once; or kept
unevaluated over a set of atoms (enumerated, each once), its body is,
at each depth below `k`, `unknown` or a value `V` relates, and below
`j - 1` one `V'` relates. -/
def Fcn {α : Type} (j k : Nat) (V V' : α → Val → Prop) (F : Val) (P : Val → Prop) (G : Val → α) : Prop :=
  (∀ v, P v → v.atom) ∧
  ((∃ g, F = .fcn g ∧ (∀ v u, (v, u) ∈ g → P v ∧ V (G v) u) ∧ (∀ v, P v → ∃ u, (v, u) ∈ g) ∧
      (g.map Prod.fst).Nodup) ∨
   (∃ S x e ρ σ, F = .lazy (.fcn S x e ρ σ) ∧ Atoms χ w j S P ∧ (∀ l, S = .set l → l.Nodup) ∧
     (∀ i < k, ∀ a, P a → Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val F) :: ρ) e) (V (G a))) ∧
     ∀ i < j - 1, ∀ a, P a → Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val F) :: ρ) e) (V' (G a))))

/-- `f[a]`, at each depth up to `k` and `j`, for `a` in its domain. -/
theorem Fcn.app {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (h : Fcn χ w j k V V' F P G) {i} (hi : i ≤ k) (hij : i ≤ j) {a} (ha : P a) :
    Good ((tie (.classical χ) w i).app F a) (V (G a)) := by
  cases i with
  | zero => exact Good.unknown
  | succ i =>
    show Good ((tie (.classical χ) w i).apply F a) _
    rcases h.2 with ⟨g, rfl, hg, hc, -⟩ | ⟨S, x, e, ρ, σ, rfl, hS, -, hbody, -⟩
    · unfold Ctx.apply
      obtain ⟨u, hu⟩ := hc a ha
      exact (lookupIn_good i (fun p hp => h.1 _ (hg p.1 p.2 hp).1) (List.mem_map.2 ⟨_, hu, rfl⟩)).imp
        fun R hR => (hg a R hR).2
    · unfold Ctx.apply
      refine (hS.mem (by omega) a).bind fun b hb => ?_
      cases b
      · exact absurd ha (by simpa using hb)
      · exact hbody i (by omega) a ha

/-- A value `force` gives: none kept unevaluated over an enumerated set. -/
def Forced (F : Val) : Prop := ∀ l x e ρ σ, F ≠ .lazy (.fcn (.set l) x e ρ σ)

/-- `force` enumerates a function kept unevaluated over an enumerated
set: still the same function. -/
theorem Fcn.force' {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (h : Fcn χ w j k V V' F P G) {i} (hi : i ≤ k) (hij : i ≤ j) :
    Good ((tie (.classical χ) w i).force F) fun F' => Fcn χ w j k V V' F' P G ∧ Forced F' := by
  rcases h.2 with ⟨g, rfl, -⟩ | ⟨S, x, e, ρ, σ, rfl, hS, hn, -⟩
  · exact Good.pure ⟨h, fun _ _ _ _ _ e => nomatch e⟩
  · cases S with
    | set ks =>
      have hl := hS.2.2.2.1 ks rfl
      unfold Ctx.force
      refine (mapM_pairs (Φ := fun v R => V (G v) R) fun v hv => soft_good (h.app hi hij ((hl v).1 hv))).bind
        fun g ⟨eg, hg⟩ => ?_
      refine (mkFcn_good i (fun p hp => h.1 _ ((hl _).1 (eg ▸ List.mem_map_of_mem hp)))
        (eg ▸ hn ks rfl)).imp fun R e' => ?_
      subst e'
      refine ⟨⟨h.1, .inl ⟨g, rfl, fun v u hvu => ⟨(hl v).1 (eg ▸ List.mem_map_of_mem (f := Prod.fst) hvu),
        hg _ hvu⟩, fun v hv => ?_, eg ▸ hn ks rfl⟩⟩, fun _ _ _ _ _ e => nomatch e⟩
      obtain ⟨q, hq, e''⟩ := List.mem_map.1 (show v ∈ g.map Prod.fst from eg ▸ (hl v).2 hv)
      exact ⟨q.2, e'' ▸ hq⟩
    | _ => exact Good.pure ⟨h, fun _ _ _ _ _ e => nomatch e⟩

theorem Fcn.force {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (h : Fcn χ w j k V V' F P G) {i} (hi : i ≤ k) (hij : i ≤ j) :
    Good ((tie (.classical χ) w i).force F) (Fcn χ w j k V V' · P G) :=
  (h.force' hi hij).imp fun _ h => h.1

/-- A function `force` gave and not enumerated: kept unevaluated over a
set not enumerated, which `notFinite` cannot answer of. -/
theorem Fcn.notFinite {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (h : Fcn χ w j k V V' F P G)
    (hf : Forced F) (hg : ∀ g, F ≠ .fcn g) {Φ : Bool → Prop} : Good (Ctx.notFinite F) Φ := by
  rcases h.2 with ⟨g, rfl, -⟩ | ⟨S, x, e, ρ, σ, rfl, hS, -⟩
  · exact absurd rfl (hg g)
  · cases S with
    | set l => exact absurd rfl (hf l x e ρ σ)
    | lazy s => simp only [Ctx.notFinite, hS.2.1 s rfl, Bool.false_eq_true, ite_false]; exact Good.unknown
    | _ => simp [Atoms, Val.isSet] at hS

theorem Fcn.notFcn {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (h : Fcn χ w j k V V' F P G)
    (hf : Forced F) (hg : ∀ g, F ≠ .fcn g) {c : Ctx} {Φ : Bool → Prop} : Good (c.notFcn F) Φ := by
  have : F.isFcn := by rcases h.2 with ⟨g, rfl, -⟩ | ⟨S, x, e, ρ, σ, rfl, -⟩ <;> rfl
  simp only [Ctx.notFcn, this, ite_true]; exact h.notFinite hf hg

/-- A function not a sequence is in no set of sequences: `apart`, FALSE here, where a key is not a number. -/
theorem notFcn_fcn (i : Nat) (g : List (Val × Val)) : (tie (.classical χ) w i).notFcn (.fcn g) = pure false := by
  unfold Ctx.notFcn; dsimp only
  split
  · rfl
  · rw [tie_O]; rfl

/-- An enumerated function's domain, the keys of its pairs. -/
theorem Fcn.keys {α : Type} {j k} {V V' : α → Val → Prop} {g P} {G : Val → α} (h : Fcn χ w j k V V' (.fcn g) P G) : ∀ v, v ∈ g.map Prod.fst ↔ P v := by
  rcases h.2 with ⟨_, e, hg, hc, -⟩ | ⟨_, _, _, _, _, e, -⟩ <;> cases e
  refine fun v => ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact (hg p.1 p.2 hp).1
  · obtain ⟨u, hu⟩ := hc v hv; exact List.mem_map.2 ⟨_, hu, rfl⟩

theorem Fcn.domain {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (h : Fcn χ w j k V V' F P G) : Good (Ctx.domain F) (Atoms χ w j · P) := by
  rcases h.2 with ⟨g, rfl, -⟩ | ⟨S, x, e, ρ, σ, rfl, hS, -, -⟩
  · exact Good.pure (atoms_set h.1 h.keys)
  · exact Good.pure hS

/-- The evaluator puts a value in order: still the same function, where
its values are so. -/
theorem Fcn.canon {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (hV : ∀ d u, V d u → V d u.canon) (h : Fcn χ w j k V V' F P G) :
    Fcn χ w j k V V' F.canon P G := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨g, rfl, hg, hc, -⟩ | ⟨S, x, e, ρ, σ, rfl, rest⟩
  · have hm : ∀ q, q ∈ g.attach.map (fun ⟨p, _⟩ => (p.1.canon, p.2.canon)) ↔
        ∃ p ∈ g, q = (p.1, p.2.canon) := fun q => by
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by rw [canon_atom (h.1 _ (hg p.1 p.2 hp).1)]⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by rw [canon_atom (h.1 _ (hg p.1 p.2 hp).1)]⟩
    refine .inl ⟨_, canon_fcn g, fun v u hvu => ?_, fun v hv => ?_, ?_⟩
    · obtain ⟨p, hp, e⟩ := (hm _).1 (mem_sortBy _ hvu)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨(hg _ _ hp).1, hV _ _ (hg _ _ hp).2⟩
    · obtain ⟨u, hu⟩ := hc v hv
      obtain ⟨b, hb, e⟩ := sortBy_complete (·.1.code) ((hm (v, u.canon)).2 ⟨_, hu, rfl⟩)
      obtain ⟨p, hp, rfl⟩ := (hm b).1 (mem_sortBy _ hb)
      have := code_inj (ground_atom (h.1 _ (hg _ _ hp).1)) (ground_atom (h.1 v hv)) e
      exact ⟨p.2.canon, this ▸ hb⟩
    · -- in order of their codes, each key once
      have hat : ∀ q ∈ sortBy (·.1.code) (g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon)), q.1.atom := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := (hm _).1 (mem_sortBy _ hq); exact h.1 _ (hg _ _ hp).1
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (pairwise_sortBy _ _).imp_of_mem fun ha hb hab e => by
        have h6 := hab.2 (congrArg Val.code e)
        have := code_lt_six (ground_atom (hat _ ha))
        rw [h6] at this
        exact List.lt_irrefl _ this
  · have e' : (Val.lazy (.fcn S x e ρ σ)).canon = .lazy (.fcn S x e ρ σ) := by unfold Val.canon; rfl
    rw [e']
    exact .inr ⟨S, x, e, ρ, σ, rfl, rest⟩

/-- An enumerated function whose pairs are those of a table, each value
as its denotation. -/
theorem fcn_table {j k κ} {V V' : Den κ → Val → Prop} {l : List (Val × D)} {g : List (Val × Val)}
    (hgn : (g.map Prod.fst).Nodup) (hn : (l.map Prod.fst).Nodup) (hk : ∀ p ∈ l, p.1.atom)
    (hg : ∀ k u, (k, u) ∈ g → ∃ y, (k, D.mk κ y) ∈ l ∧ V y u)
    (hc : ∀ p ∈ l, ∃ u, (p.1, u) ∈ g) : Fcn χ w j k V V' (.fcn g) (· ∈ l.map Prod.fst) (D.tableG κ l) := by
  refine ⟨fun v hv => ?_, .inl ⟨g, rfl, fun k u hku => ?_, fun v hv => ?_, hgn⟩⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact hk p hp
  · obtain ⟨d, h1, h2⟩ := hg k u hku
    exact ⟨List.mem_map_of_mem (f := Prod.fst) h1, by rw [D.tableG_eq hn h1]; exact h2⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact hc p hp

/-- An enumerated set of atoms the evaluator gives lists each once. -/
theorem nodup_atoms {l : List Val} (hc : Canon (.set l)) (ha : ∀ u ∈ l, u.atom) : l.Nodup := by
  cases hc with
  | set _ hp =>
    exact (strict (fun a h => ground_atom (ha a h)) hp).imp fun h e => by subst e; exact List.lt_irrefl _ h

theorem denFields_eq (δ) : ∀ fields : List (String × Expr),
    denFields δ fields = fields.map fun fe => (.str fe.1, den δ fe.2)
  | [] => rfl
  | (f, e) :: l => by simp [denFields, denFields_eq δ l]

/-- An operator of two integers, denoted. -/
theorem den_int {δ o a b m n} (ho : o ∈ D.intOps) (ha : den δ a = ⟨.atom, .int m⟩)
    (hb : den δ b = ⟨.atom, .int n⟩) : den δ (.op o [a, b]) = D.arith o m n := by
  simp only [D.intOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [den, ha, hb, D.intOps]

theorem keys_atom {n k} (h : k ∈ keys n) : k.atom := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; rfl

theorem keys_nodup (n) : (keys n).Nodup :=
  nodup_map (fun a b e => by simp only [Val.int.injEq] at e; omega) List.nodup_range

theorem dens_eq (δ) : ∀ ts : List Expr, dens δ ts = ts.map (den δ)
  | [] => by simp [dens]
  | t :: ts => by simp [dens, dens_eq δ ts]

/-- `o` is TLA⁺'s, not a definition's. -/
def Builtin (w : World) (ρ : Env) (o : String) : Prop := ρ.lookup o = none ∧ w.defs.lookup o = none

theorem Builtin.lookup {ρ o} (h : Builtin w ρ o) (k) : (tie (.classical χ) w k).lookup ρ o = none := by
  unfold Ctx.lookup; rw [tie_w, h.1, h.2]; rfl

/-- What the evaluator binds an operator's parameter to: an operator for
`LAMBDA` or an operator's name, else the expression. -/
def argDef (w : World) (ρ : Env) : Expr → Def
  | .lambda ps e => .op ps e ρ
  | e@(.name g) => match ρ.lookup g <|> w.defs.lookup g with
    | some d@(.op (_ :: _) _ _) => d
    | _ => .expr e ρ
  | e => .expr e ρ

theorem arg_eq (c : Ctx) {w} (hw : c.w = w) (ρ a) : c.arg ρ a = argDef w ρ a := by
  subst hw; cases a <;> rfl

/-- An expression whose value, where it has one, is a function
enumerated: a tuple, a record, or an `EXCEPT` of one down paths of a
key at least, through `IF` and `LET`. -/
inductive Table (w : World) : Env → Expr → Prop
  | tuple {ρ ts} : Builtin w ρ "<<>>" → Table w ρ (.op "<<>>" ts)
  | record {ρ fields} : Table w ρ (.record fields)
  | except {ρ f us} : Table w ρ f → us ≠ [] → (∀ u ∈ us, u.1 ≠ []) → Table w ρ (.except f us)
  | ite {ρ p a b} : Builtin w ρ "IF" → Table w ρ a → Table w ρ b → Table w ρ (.op "IF" [p, a, b])
  | letIn {ρ x d body} : Table w ((x, .expr d ρ) :: ρ) body → Table w ρ (.letIn x [] d body)


/-! ## Sets enumerated -/

/-- `l` enumerates the members `Q` holds of, `F` saying when an element
is as a member says: each element is as one of them, and each of them
has an element as it. -/
def Elems {α : Type} (F : α → Val → Prop) (l : List Val) (Q : α → Prop) : Prop :=
  (∀ u ∈ l, ∃ y, Q y ∧ F y u) ∧ ∀ y, Q y → ∃ u ∈ l, F y u

theorem Elems.imp {α} {F F' : α → Val → Prop} {l Q} (h : Elems F l Q) (f : ∀ y u, F y u → F' y u) :
    Elems F' l Q :=
  ⟨fun u hu => let ⟨y, hy, h'⟩ := h.1 u hu; ⟨y, hy, f _ _ h'⟩,
   fun y hy => let ⟨u, hu, h'⟩ := h.2 y hy; ⟨u, hu, f _ _ h'⟩⟩

theorem Elems.congr {α} {F : α → Val → Prop} {l Q Q'} (h : Elems F l Q) (e : ∀ y, Q y ↔ Q' y) :
    Elems F l Q' := by
  have : Q = Q' := funext fun y => propext (e y)
  exact this ▸ h

theorem Elems.append {α} {F : α → Val → Prop} {x y Q Q'} (hx : Elems F x Q) (hy : Elems F y Q') :
    Elems F (x ++ y) fun d => Q d ∨ Q' d :=
  ⟨fun u hu => (List.mem_append.1 hu).elim (fun h => let ⟨d, q, hF⟩ := hx.1 u h; ⟨d, .inl q, hF⟩)
      fun h => let ⟨d, q, hF⟩ := hy.1 u h; ⟨d, .inr q, hF⟩,
   fun d hd => hd.elim (fun q => let ⟨u, hu, hF⟩ := hx.2 d q; ⟨u, List.mem_append_left _ hu, hF⟩)
      fun q => let ⟨u, hu, hF⟩ := hy.2 d q; ⟨u, List.mem_append_right _ hu, hF⟩⟩

/-- `sortBy` keeps each value of key `[6]`. -/
theorem nub_six {α : Type} : ∀ {l : List (List Int × α)} {a}, a ∈ l → a.1 = [6] → a ∈ sortBy.nub l
  | [], _, h, _ => by cases h
  | b :: l, a, h, ha => by
    rw [sortBy.nub]
    by_cases e : a = b
    · subst e; exact .head _
    · refine .tail _ (nub_six (mem_dropWhile ?_ ((List.mem_cons.1 h).resolve_left e)) ha)
      rw [ha]
      by_cases hb : b.1 = [6]
      · simp [hb]
      · simp [hb, Ne.symm hb]
termination_by l => l.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

theorem mem_sortBy_six {α : Type} (k : α → List Int) {l : List α} {a} (h : a ∈ l) (ha : k a = [6]) :
    a ∈ sortBy k l := by
  have : (k a, a) ∈ (l.map fun a => (k a, a)).mergeSort fun p q => decide (p.1 ≤ q.1) :=
    (List.mergeSort_perm _ _).mem_iff.2 (List.mem_map.2 ⟨a, h, rfl⟩)
  exact List.mem_map.2 ⟨_, nub_six this ha, rfl⟩

/-- The evaluator puts an enumerated set in order: still the same, where
its elements are. -/
theorem Elems.canon {α} {F : α → Val → Prop} (hF : ∀ y u, F y u → F y u.canon) {l Q} (h : Elems F l Q) :
    Elems F (sortBy Val.code (l.attach.map fun ⟨a, _⟩ => a.canon)) Q := by
  have hm : ∀ v, v ∈ l.attach.map (fun ⟨a, _⟩ => a.canon) ↔ ∃ a ∈ l, v = a.canon := fun v => by
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩
  refine ⟨fun u hu => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (hm u).1 (mem_sortBy _ hu)
    obtain ⟨y, hy, hA⟩ := h.1 a ha
    exact ⟨y, hy, hF _ _ hA⟩
  · obtain ⟨a, ha, hA⟩ := h.2 y hy
    have hc : a.canon ∈ l.attach.map (fun ⟨a, _⟩ => a.canon) := (hm _).2 ⟨a, ha, rfl⟩
    by_cases hg : a.canon.ground
    · obtain ⟨b, hb, e⟩ := sortBy_complete Val.code hc
      have gb : b.ground := by
        refine Classical.byContradiction fun ng => ?_
        have h6 : b.code = [6] := by simp [Val.code, ng]
        have := code_lt_six hg
        rw [← e, h6] at this
        exact List.lt_irrefl _ this
      exact ⟨b, hb, code_inj gb hg e ▸ hF _ _ hA⟩
    · exact ⟨_, mem_sortBy_six _ hc (by simp [Val.code, hg]), hF _ _ hA⟩

variable (χ w) in
/-- `=` at depth `k` answers `E` between values as `F` says. -/
def EqAt {α : Type} (k : Nat) (F : α → Val → Prop) (E : α → α → Prop) : Prop :=
  ∀ y y' A B, F y A → F y' B → Good ((tie (.classical χ) w k).eq A B) (· = true ↔ E y y')

/-- Enumerating values: each kept is one of them, and what one is as, one
kept is as. -/
theorem distinct_elems {α} (k) {F : α → Val → Prop} {E : α → α → Prop} (heq : EqAt χ w k F E)
    (hc : ∀ {y y' u}, F y' u → E y y' → F y u) {vs : List Val} (hv : ∀ u ∈ vs, ∃ y, F y u) :
    Good ((tie (.classical χ) w k).distinct vs) fun z => (∀ u ∈ z, u ∈ vs) ∧
      ∀ v ∈ vs, ∀ y, F y v → ∃ u ∈ z, F y u := by
  unfold Ctx.distinct
  have : ∀ (vs out : List Val), (∀ u ∈ vs, ∃ y, F y u) → (∀ u ∈ out, ∃ y, F y u) →
      Good (vs.foldlM (fun out v => do
        pure (if ← settle (anyOf (out.map ((tie (.classical χ) w k).eq v))) then out else out ++ [v])) out)
        (fun r => (∀ u ∈ r, u ∈ out ∨ u ∈ vs) ∧ (∀ u ∈ out, u ∈ r) ∧
          ∀ v ∈ vs, ∀ y, F y v → ∃ u ∈ r, F y u) := by
    intro vs
    induction vs with
    | nil => intro out _ _; exact Good.pure ⟨fun u hu => .inl hu, fun _ h => h, fun _ h => nomatch h⟩
    | cons a vs ih =>
      intro out hv ho
      rw [List.foldlM_cons]
      obtain ⟨ya, ha⟩ := hv a (.head _)
      -- `a` against each kept: an answer says how all they are as are related.
      have hany := anyOf_good (out.map fun u => ((tie (.classical χ) w k).eq a u,
        ∀ y y', F y a → F y' u → E y y')) fun q hq => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
        obtain ⟨y0, h0⟩ := ho u hu
        exact fun kn => let ⟨b, e, hb⟩ := heq _ _ _ _ ha h0 kn
          ⟨b, e, fun hb1 y y' hy hy' => ((heq _ _ _ _ hy hy').ok e).1 hb1, fun h => hb.2 (h ya y0 ha h0)⟩
      rw [List.map_map] at hany
      refine Good.bind (Φ := fun r : List Val => (∀ u ∈ r, ∃ y, F y u) ∧
          (∀ u ∈ r, u ∈ out ∨ u = a) ∧ (∀ u ∈ out, u ∈ r) ∧ ∀ y, F y a → ∃ u ∈ r, F y u)
        ((soft_good hany).bind fun b hb => Good.pure ?_) fun r ⟨hr, h1, h2, h3⟩ =>
          (ih r (fun u hu => hv u (.tail _ hu)) hr).imp fun r' ⟨g1, g2, g3⟩ => ⟨?_, ?_, ?_⟩
      · cases b
        · refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => List.mem_append_left _ hu,
            fun y hy => ⟨a, List.mem_append_right _ (.head _), hy⟩⟩
          · rcases List.mem_append.1 hu with h | h
            · exact ho u h
            · rw [List.mem_singleton.1 h]; exact ⟨ya, ha⟩
          · rcases List.mem_append.1 hu with h | h
            · exact .inl h
            · exact .inr (List.mem_singleton.1 h)
        · obtain ⟨q, hq, hp⟩ := hb.1 rfl
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
          refine ⟨ho, fun u hu => .inl hu, fun _ h => h, fun y hy => ?_⟩
          obtain ⟨y0, h0⟩ := ho u hu
          exact ⟨u, hu, hc h0 (hp y y0 hy h0)⟩
      · intro u hu
        rcases g1 u hu with h | h
        · rcases h1 u h with h | rfl
          · exact .inl h
          · exact .inr (.head _)
        · exact .inr (.tail _ h)
      · exact fun u hu => g2 u (h2 u hu)
      · intro v hv y hy
        rcases List.mem_cons.1 hv with rfl | hv
        · obtain ⟨u, hu, hA⟩ := h3 y hy; exact ⟨u, g2 u hu, hA⟩
        · exact g3 v hv y hy
  exact (this vs [] hv (fun _ h => nomatch h)).imp fun r hr =>
    ⟨fun u hu => (hr.1 u hu).resolve_left (fun h => nomatch h), hr.2.2⟩

theorem mkSet_elems {α} (k) {F : α → Val → Prop} {E : α → α → Prop} (heq : EqAt χ w k F E)
    (hc : ∀ {y y' u}, F y' u → E y y' → F y u) {vs : List Val} (hv : ∀ u ∈ vs, ∃ y, F y u) :
    Good ((tie (.classical χ) w k).mkSet vs) fun R => ∃ z, R = .set z ∧ (∀ u ∈ z, u ∈ vs) ∧
      ∀ v ∈ vs, ∀ y, F y v → ∃ u ∈ z, F y u := by
  unfold Ctx.mkSet
  split
  · exact Good.unknown
  exact (distinct_elems k heq hc hv).map fun z hz => ⟨z, rfl, hz⟩

/-- The values `distinct` keeps: `=` answered `FALSE` between each two,
so no two are as `E`-related ones. -/
theorem distinct_apart_good {α} (k) {F : α → Val → Prop} {E : α → α → Prop} (heq : EqAt χ w k F E)
    {vs : List Val} (hv : ∀ u ∈ vs, ∃ y, F y u) :
    Good ((tie (.classical χ) w k).distinct vs) fun z =>
      z.Pairwise fun u v => ∀ y y', F y u → F y' v → ¬ E y' y := by
  unfold Ctx.distinct
  have : ∀ (vs out : List Val), (∀ u ∈ vs, ∃ y, F y u) → (∀ u ∈ out, ∃ y, F y u) →
      out.Pairwise (fun u v => ∀ y y', F y u → F y' v → ¬ E y' y) →
      Good (vs.foldlM (fun out v => do
        pure (if ← settle (anyOf (out.map ((tie (.classical χ) w k).eq v))) then out else out ++ [v])) out)
        fun z => z.Pairwise fun u v => ∀ y y', F y u → F y' v → ¬ E y' y := by
    intro vs
    induction vs with
    | nil => intro out _ _ hp; exact Good.pure hp
    | cons a vs ih =>
      intro out hv ho hp
      rw [List.foldlM_cons]
      obtain ⟨ya, ha⟩ := hv a (.head _)
      have hany := anyOf_good (out.map fun u => ((tie (.classical χ) w k).eq a u,
        ∃ y y', F y a ∧ F y' u ∧ E y y')) fun q hq => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
        obtain ⟨y0, h0⟩ := ho u hu
        exact fun kn => let ⟨b, e, hb⟩ := heq _ _ _ _ ha h0 kn
          ⟨b, e, fun hb1 => ⟨ya, y0, ha, h0, hb.1 hb1⟩,
            fun ⟨y, y', hy, hy', hE⟩ => ((heq _ _ _ _ hy hy').ok e).2 hE⟩
      rw [List.map_map] at hany
      refine Good.bind (Φ := fun r : List Val => (∀ u ∈ r, ∃ y, F y u) ∧
          r.Pairwise fun u v => ∀ y y', F y u → F y' v → ¬ E y' y)
        ((soft_good hany).bind fun b hb => Good.pure ?_) fun r ⟨h1, h2⟩ => ih r (fun u hu => hv u (.tail _ hu)) h1 h2
      cases b
      · refine ⟨fun u hu => ?_, ?_⟩
        · rcases List.mem_append.1 hu with h | h
          · exact ho u h
          · rw [List.mem_singleton.1 h]; exact ⟨ya, ha⟩
        · refine List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, fun u hu v hv y y' hy hy' hE => ?_⟩
          rw [List.mem_singleton.1 hv] at hy'
          exact absurd (hb.2 ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, y', y, hy', hy, hE⟩) Bool.false_ne_true
      · exact ⟨ho, hp⟩
  exact this vs [] hv (fun _ h => nomatch h) .nil

/-- Enumerating the elements of an enumeration, as a set. -/
theorem elems_mkSet {α} (k) {F : α → Val → Prop} {E : α → α → Prop} (heq : EqAt χ w k F E)
    (hc : ∀ {y y' u}, F y' u → E y y' → F y u) {vs Q} (h : Elems F vs Q) :
    Good ((tie (.classical χ) w k).mkSet vs) fun R => ∃ z, R = .set z ∧ Elems F z Q :=
  (mkSet_elems k heq hc fun u hu => let ⟨y, _, hF⟩ := h.1 u hu; ⟨y, hF⟩).imp fun _ ⟨z, e, h1, h2⟩ =>
    ⟨z, e, fun u hu => h.1 u (h1 u hu), fun y hy => let ⟨v, hv, hF⟩ := h.2 y hy; h2 v hv y hF⟩

/-- The elements of an enumeration a test keeps, `R` of each. -/
theorem elems_filter {α} (k) {F : α → Val → Prop} {E : α → α → Prop} (heq : EqAt χ w k F E)
    (hc : ∀ {y y' u}, F y' u → E y y' → F y u) {l Q} (hl : Elems F l Q) {p : Val → M Bool}
    {R : α → Prop} (hp : ∀ u y, F y u → Q y → Good (p u) (· = true ↔ R y)) :
    Good (l.filterM p >>= (tie (.classical χ) w k).mkSet)
      fun S => ∃ z, S = .set z ∧ Elems F z fun y => Q y ∧ R y := by
  refine (filterM_split (Φ := fun u c => ∀ y, F y u → Q y → (c = true ↔ R y))
    fun u hu => ?_).bind fun r ⟨h1, h2⟩ => elems_mkSet k heq hc ⟨fun u hu => ?_, fun y ⟨hq, hr⟩ => ?_⟩
  · obtain ⟨y0, q0, h0⟩ := hl.1 u hu
    exact fun kn => let ⟨c, e, _⟩ := hp u y0 h0 q0 kn
      ⟨c, e, fun y hy hq => (hp u y hy hq).ok e⟩
  · obtain ⟨hu, hΦ⟩ := h1 u hu
    obtain ⟨y0, q0, h0⟩ := hl.1 u hu
    exact ⟨y0, ⟨q0, (hΦ y0 h0 q0).1 rfl⟩, h0⟩
  · obtain ⟨u, hu, hA⟩ := hl.2 y hq
    rcases h2 u hu with h | h
    · exact ⟨u, h, hA⟩
    · exact absurd ((h y hA hq).2 hr) (by simp)

/-- `\A` over an enumeration, where it answers. -/
theorem elems_all (k) {α} {F : α → Val → Prop} {l Q} (hl : Elems F l Q) {p : Val → M Bool} {R : α → Prop}
    (hp : ∀ u y, F y u → Q y → Good (p u) (· = true ↔ R y)) :
    Good ((tie (.classical χ) w k).all (.set l) p) (· = true ↔ ∀ y, Q y → R y) := by
  show Good (strictAll (l.map p)) _
  have := strictAll_good (l.map fun u => (p u, ∀ y, F y u → Q y → R y)) fun q hq => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    obtain ⟨y0, q0, h0⟩ := hl.1 u hu
    exact fun kn => let ⟨b, e, hb⟩ := hp u y0 h0 q0 kn
      ⟨b, e, fun hb1 y hy hq => ((hp u y hy hq).ok e).1 hb1, fun h => hb.2 (h y0 h0 q0)⟩
  rw [List.map_map] at this
  refine this.imp fun b hb => hb.trans ⟨fun h y hq => ?_, fun h q hq => ?_⟩
  · obtain ⟨u, hu, hA⟩ := hl.2 y hq
    exact h _ (List.mem_map.2 ⟨u, hu, rfl⟩) y hA hq
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
    exact fun y _ hq => h y hq

/-- `\A` over an enumeration, a member that decides it deciding it, where it answers. -/
theorem elems_allOf {α} {F : α → Val → Prop} {l Q} (hl : Elems F l Q) {p : Val → M Bool} {R : α → Prop}
    (hp : ∀ u y, F y u → Q y → Good (p u) (· = true ↔ R y)) :
    Good (allOf (l.map p)) (· = true ↔ ∀ y, Q y → R y) := by
  have := allOf_good (l.map fun u => (p u, ∀ y, F y u → Q y → R y)) fun q hq => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    obtain ⟨y0, q0, h0⟩ := hl.1 u hu
    exact fun kn => let ⟨b, e, hb⟩ := hp u y0 h0 q0 kn
      ⟨b, e, fun hb1 y hy hq => ((hp u y hy hq).ok e).1 hb1, fun h => hb.2 (h y0 h0 q0)⟩
  rw [List.map_map] at this
  refine this.imp fun b hb => hb.trans ⟨fun h y hq => ?_, fun h q hq => ?_⟩
  · obtain ⟨u, hu, hA⟩ := hl.2 y hq
    exact h _ (List.mem_map.2 ⟨u, hu, rfl⟩) y hA hq
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
    exact fun y _ hq => h y hq

/-- `\E` over an enumeration, a member that decides it deciding it, where it answers. -/
theorem elems_anyOf {α} {F : α → Val → Prop} {l Q} (hl : Elems F l Q) {p : Val → M Bool} {R : α → Prop}
    (hp : ∀ u y, F y u → Q y → Good (p u) (· = true ↔ R y)) :
    Good (anyOf (l.map p)) (· = true ↔ ∃ y, Q y ∧ R y) := by
  have := anyOf_good (l.map fun u => (p u, ∃ y, F y u ∧ Q y ∧ R y)) fun q hq => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    obtain ⟨y0, q0, h0⟩ := hl.1 u hu
    exact fun kn => let ⟨b, e, hb⟩ := hp u y0 h0 q0 kn
      ⟨b, e, fun hb1 => ⟨y0, h0, q0, hb.1 hb1⟩, fun ⟨y, hy, hq, hr⟩ => ((hp u y hy hq).ok e).2 hr⟩
  rw [List.map_map] at this
  refine this.imp fun b hb => hb.trans ⟨fun ⟨q, hq, h⟩ => ?_, fun ⟨y, hq, hr⟩ => ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
    obtain ⟨y, -, hq, hr⟩ := h
    exact ⟨y, hq, hr⟩
  · obtain ⟨u, hu, hA⟩ := hl.2 y hq
    exact ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, y, hA, hq, hr⟩

/-- Membership in an enumeration, where it answers. -/
theorem elems_mem (i) {α} {F : α → Val → Prop} {E : α → α → Prop} (heq : ∀ j < i, EqAt χ w j F E)
    (hr : ∀ y, E y y) {l Q} (hl : Elems F l Q) (hQ : ∀ y y', E y y' → Q y' → Q y) {y A} (hA : F y A) :
    Good ((tie (.classical χ) w i).mem A (.set l)) (· = true ↔ Q y) := by
  cases i with
  | zero => exact Good.unknown
  | succ j =>
    rw [tie_mem]; unfold Ctx.member
    have := anyOf_good (l.map fun u => ((tie (.classical χ) w j).eq A u,
      ∃ y', F y' u ∧ E y y' ∧ Q y')) fun q hq => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      obtain ⟨y0, q0, h0⟩ := hl.1 u hu
      exact fun kn => let ⟨b, e, hb⟩ := heq j (Nat.lt_succ_self _) _ _ _ _ hA h0 kn
        ⟨b, e, fun hb1 => ⟨y0, h0, hb.1 hb1, q0⟩,
          fun ⟨y', hy', hE, _⟩ => ((heq j (Nat.lt_succ_self _) _ _ _ _ hA hy').ok e).2 hE⟩
    rw [List.map_map] at this
    refine this.imp fun b hb => hb.trans ⟨fun ⟨q, hq, h⟩ => ?_, fun hy => ?_⟩
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
      obtain ⟨y', -, hE, hy'⟩ := h
      exact hQ _ _ hE hy'
    · obtain ⟨u, hu, hA'⟩ := hl.2 y hy
      exact ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, y, hA', hr y, hy⟩

/-! ## Kinds -/

/-- The kind `n` functions down. -/
def Kind.at : Kind → Nat → Kind
  | .fcn κ, n + 1 => κ.at n
  | κ, _ => κ

theorem Kind.at_zero (κ : Kind) : κ.at 0 = κ := by cases κ <;> rfl

/-- There are `n` functions down. -/
def Kind.deep : Kind → Nat → Prop
  | _, 0 => True
  | .fcn κ, n + 1 => κ.deep n
  | _, _ + 1 => False

/-- A kind whose claims do not depend on the depth observed: one with no
functions in it. -/
def Kind.plain : Kind → Prop
  | .fcn _ => False
  | .set κ => κ.plain
  | _ => True

/-- `R` is claimed alike at every depth: of a plain kind, or a function
to one, enumerated. -/
def Settled (κ : Kind) (R : Val) : Prop := κ.plain ∨ ∃ κ', κ = .fcn κ' ∧ κ'.plain ∧ ∃ g, R = .fcn g

/-- `(j', k')` is below `(j, k)`: the same level and no deeper, or a lower
level and no deeper than it. -/
def Below (j' k' j k : Nat) : Prop := (j' = j ∧ k' ≤ k) ∨ (j' < j ∧ k' ≤ j')

theorem Below.refl (j k : Nat) : Below j k j k := .inl ⟨rfl, Nat.le_refl _⟩

theorem Below.diag {a b : Nat} (h : a ≤ b) : Below a a b b := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact .inr ⟨h, Nat.le_refl _⟩
  · exact .inl ⟨rfl, Nat.le_refl _⟩

theorem Below.trans {a b c d e f : Nat} (h : Below a b c d) (h' : Below c d e f) : Below a b e f := by
  unfold Below at *; omega

/-- One level down, no deeper than it. -/
theorem Below.down (j k : Nat) (hj : 0 < j) : Below (j - 1) (j - 1) j k := .inr ⟨by omega, Nat.le_refl _⟩

theorem Below.level {j' k' j k} (h : Below j' k' j k) : j' ≤ j := by unfold Below at h; omega

/-! ## Values as their denotations say -/

theorem Fcn.congr {α} {j k} {V V' : α → Val → Prop} {F P P'} {G G' : Val → α} (h : Fcn χ w j k V V' F P G)
    (hP : ∀ v, P v ↔ P' v) (hV : ∀ v, P v → ∀ R, V (G v) R → V (G' v) R)
    (hV' : ∀ v, P v → ∀ R, V' (G v) R → V' (G' v) R) : Fcn χ w j k V V' F P' G' := by
  refine ⟨fun v hv => h.1 v ((hP v).2 hv), ?_⟩
  rcases h.2 with ⟨g, e, hg, hc, hgn⟩ | ⟨S, x, b, ρ, σ, e, hS, hn, hb, hd⟩
  · exact .inl ⟨g, e, fun v u hvu => ⟨(hP v).1 (hg v u hvu).1, hV v (hg v u hvu).1 u (hg v u hvu).2⟩,
      fun v hv => hc v ((hP v).2 hv), hgn⟩
  · exact .inr ⟨S, x, b, ρ, σ, e, hS.congr hP, hn,
      fun i hi a ha => (hb i hi a ((hP a).2 ha)).imp (hV a ((hP a).2 ha)),
      fun i hi a ha => (hd i hi a ((hP a).2 ha)).imp (hV' a ((hP a).2 ha))⟩

variable (χ w) in
/-- A value as a denotation of a kind says, at level `j` for what an
evaluation of depth up to `k` observes of it and at level `j - 1` for
the rest: an atom; a Boolean; a function from atoms to values of a kind,
its values as claimed at `(j, k)`, and below `j - 1` at `(j - 1, j - 1)`;
a set of atoms (`Atoms j`, enumerated or kept unevaluated); or a set of
other values, enumerated, each element as a member says and each member
as an element (`Elems`). -/
def Fits : Nat → Nat → (κ : Kind) → Den κ → Val → Prop
  | _, _, .atom, d, R => R.atom ∧ d = R
  | _, _, .bool, p, R => ∃ b, R = .bool b ∧ (b = true ↔ p)
  | j, k, .fcn κ, f, R => Fcn χ w j k (Fits j k κ) (Fits (j - 1) (j - 1) κ) R f.1 f.2
  | j, _, .set .atom, S, R => Atoms χ w j R S
  | j, k, .set κ, S, R => ∃ l, R = .set l ∧ Elems (Fits j k κ) l (Den.mem κ S)

variable (χ w) in
/-- A value as a denotation says, of the kind it is of. -/
def FitsD (j k : Nat) (κ : Kind) (x : D) (R : Val) : Prop := ∃ d, x = ⟨κ, d⟩ ∧ Fits χ w j k κ d R

theorem FitsD.get {j k κ x R} (h : FitsD χ w j k κ x R) : Fits χ w j k κ (x.get κ) R := by
  obtain ⟨d, rfl, h⟩ := h; simpa using h

/-- An enumerated set, its elements as its members say. -/
theorem Fits.of_elems {j k κ S l} (h : Elems (Fits χ w j k κ) l (Den.mem κ S)) :
    Fits χ w j k (.set κ) S (.set l) := by
  cases κ with
  | atom =>
    refine atoms_set (fun v hv => ?_) fun v => ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨u, -, hu, rfl⟩ := h.2 v hv; exact hu
    · obtain ⟨y, hy, -, rfl⟩ := h.1 v hv; exact hy
    · obtain ⟨u, hu, -, rfl⟩ := h.2 v hv; exact hu
  | _ => exact ⟨l, rfl, h⟩

theorem Fits.elems {j k κ S l} (h : Fits χ w j k (.set κ) S (.set l)) :
    Elems (Fits χ w j k κ) l (Den.mem κ S) := by
  cases κ with
  | atom =>
    have hl := h.2.2.2.1 l rfl
    exact ⟨fun u hu => ⟨u, (hl u).1 hu, h.2.2.1 u ((hl u).1 hu), rfl⟩,
      fun y hy => ⟨y, (hl y).2 hy, h.2.2.1 y hy, rfl⟩⟩
  | _ => obtain ⟨l', e, h'⟩ := h; cases e; exact h'

/-- A set is enumerated, or a set of atoms kept unevaluated. -/
theorem Fits.cases_set {j k κ S R} (h : Fits χ w j k (.set κ) S R) :
    (∃ l, R = .set l) ∨ (κ = .atom ∧ ∃ s, R = .lazy s) := by
  cases κ with
  | atom =>
    have := h.isSet
    cases R <;> simp_all [Val.isSet]
  | _ => obtain ⟨l, rfl, -⟩ := h; exact .inl ⟨l, rfl⟩

theorem Fits.isSet {j k κ S R} (h : Fits χ w j k (.set κ) S R) : R.isSet := by
  rcases h.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
  · rfl
  · exact Atoms.isSet h

/-- A value with nothing kept unevaluated is as one denotation, up to `=`. -/
theorem Fits.functional {j k} : ∀ {κ} {d d' : Den κ} {R : Val}, R.ground →
    Fits χ w j k κ d R → Fits χ w j k κ d' R → Den.eqv κ d d'
  | .atom, _, _, _, _, ⟨_, rfl⟩, ⟨_, rfl⟩ => rfl
  | .bool, _, _, _, _, ⟨b, e, hb⟩, ⟨b', e', hb'⟩ => by
    rw [e] at e'; cases e'; exact hb.symm.trans hb'
  | .fcn κ, f, f', R, g, hf, hf' => by
    rcases hf.2 with ⟨l, rfl, hl, hd, -⟩ | ⟨_, _, _, _, _, rfl, _⟩
    · rcases hf'.2 with ⟨l', e, hl', hd', -⟩ | ⟨_, _, _, _, _, e, _⟩
      · cases e
        have gl := (ground_fcn l).1 g
        refine ⟨fun v => ⟨fun hv => ?_, fun hv => ?_⟩, fun v hv => ?_⟩
        · obtain ⟨u, hu⟩ := hd v hv; exact (hl' v u hu).1
        · obtain ⟨u, hu⟩ := hd' v hv; exact (hl v u hu).1
        · obtain ⟨u, hu⟩ := hd v hv
          exact Fits.functional (gl _ hu).2 (hl v u hu).2 (hl' v u hu).2
      · cases e
    · simp [Val.ground] at g
  | .set κ, S, S', R, g, hS, hS' => by
    rcases hS.cases_set with ⟨l, rfl⟩ | ⟨-, s, rfl⟩
    · have gl := (ground_set l).1 g
      have ex := Fits.elems hS
      have ex' := Fits.elems hS'
      -- a member of one is as an element is, and so a member of the other
      have side : ∀ {S S' : Den (.set κ)}, Elems (Fits χ w j k κ) l (Den.mem κ S) →
          Elems (Fits χ w j k κ) l (Den.mem κ S') → ∀ d, Den.mem κ S d → Den.mem κ S' d :=
        fun ex ex' d hd =>
          let ⟨u, hu, fu⟩ := ex.2 d hd
          let ⟨d', hd', fu'⟩ := ex'.1 u hu
          Den.mem_congr hd' (Den.eqv_symm (Fits.functional (gl u hu) fu fu'))
      exact Den.eqv_set.2 fun d => ⟨side ex ex' d, side ex' ex d⟩
    · simp [Val.ground] at g

theorem Fits.canon {j k} : ∀ {κ d R}, Fits χ w j k κ d R → Fits χ w j k κ d R.canon
  | .atom, _, _, h => by rw [canon_atom h.1]; exact h
  | .bool, _, _, ⟨b, e, hb⟩ => ⟨b, by rw [e]; unfold Val.canon; rfl, hb⟩
  | .fcn _, _, _, h => Fcn.canon (fun _ _ h => Fits.canon h) h
  | .set κ, _, R, h => by
    rcases h.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
    · rw [canon_set]; exact Fits.of_elems ((Fits.elems h).canon fun _ _ h => Fits.canon h)
    · exact Atoms.canon h

theorem Fits.mono : ∀ {κ j k j' k' d R}, Below j' k' j k → Fits χ w j k κ d R → Fits χ w j' k' κ d R
  | .atom, _, _, _, _, _, _, _, h => h
  | .bool, _, _, _, _, _, _, _, h => h
  | .set κ, _, _, _, _, _, R, hb, h => by
    rcases h.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
    · exact Fits.of_elems ((Fits.elems h).imp fun _ _ h => Fits.mono hb h)
    · exact Atoms.mono h hb.level
  | .fcn κ, j, k, j', k', _, _, hb, hF => by
    refine ⟨hF.1, ?_⟩
    rcases hF.2 with ⟨g, e, hg, hc, hgn⟩ | ⟨S, x, b, ρ, σ, e, hS, hl, hsh, hdp⟩
    · exact .inl ⟨g, e, fun v u h => ⟨(hg v u h).1, Fits.mono hb (hg v u h).2⟩, hc, hgn⟩
    rcases hb with ⟨rfl, hk⟩ | ⟨hj, hk⟩
    · exact .inr ⟨S, x, b, ρ, σ, e, hS, hl, fun i hi a ha' =>
        (hsh i (by omega) a ha').imp fun _ h => Fits.mono (.inl ⟨rfl, hk⟩) h, hdp⟩
    · refine .inr ⟨S, x, b, ρ, σ, e, hS.mono (by omega), hl, fun i hi a ha' => ?_, fun i hi a ha' => ?_⟩
      · exact (hdp i (by omega) a ha').imp fun _ h => Fits.mono (by unfold Below; omega) h
      · exact (hdp i (by omega) a ha').imp fun _ h => Fits.mono (Below.diag (by omega)) h

/-- A plain kind claims the same at every depth observed. -/
theorem Fits.plain : ∀ {κ j k k' d R}, κ.plain → Fits χ w j k κ d R → Fits χ w j k' κ d R
  | .atom, _, _, _, _, _, _, h => h
  | .bool, _, _, _, _, _, _, h => h
  | .fcn _, _, _, _, _, _, hκ, _ => hκ.elim
  | .set κ, _, _, _, _, R, hκ, h => by
    rcases h.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
    · exact Fits.of_elems ((Fits.elems h).imp fun _ _ h => Fits.plain (κ := κ) hκ h)
    · exact h

/-- A value settled claims the same at every depth observed. -/
theorem Fits.settled {κ j k k' d R} (h : Fits χ w j k κ d R) (hR : Settled κ R) : Fits χ w j k' κ d R := by
  rcases hR with hκ | ⟨κ', rfl, hκ, g, rfl⟩
  · exact Fits.plain hκ h
  · have hF : Fcn χ w j k (Fits χ w j k κ') (Fits χ w (j - 1) (j - 1) κ') (.fcn g) d.1 d.2 := h
    obtain ⟨g', e, hg, hc⟩ := hF.2.resolve_right fun ⟨_, _, _, _, _, e, _⟩ => by cases e
    exact ⟨hF.1, .inl ⟨g', e, fun v u h => ⟨(hg v u h).1, Fits.plain hκ (hg v u h).2⟩, hc⟩⟩

/-- What a value is as, anything `=` to it, it is as. -/
theorem Fits.congr : ∀ {κ j k} {d d' : Den κ} {R}, Den.eqv κ d d' → Fits χ w j k κ d R → Fits χ w j k κ d' R
  | .atom, _, _, _, _, _, e, ⟨ha, h⟩ => ⟨ha, e ▸ h⟩
  | .bool, _, _, _, _, _, e, ⟨b, hR, hb⟩ => ⟨b, hR, hb.trans e⟩
  | .fcn _, _, _, _, _, _, e, hF =>
    Fcn.congr hF e.1 (fun v hv _ h => Fits.congr (e.2 v hv) h) (fun v hv _ h => Fits.congr (e.2 v hv) h)
  | .set κ, _, _, _, _, R, e, h => by
    rcases h.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
    · exact Fits.of_elems ((Fits.elems h).congr fun y => Den.eqv_set.1 e y)
    · exact Atoms.congr h fun v => Den.eqv_set.1 e v

/-- `force` keeps a value as its denotation says. -/
theorem Fits.force {j k i} (hi : i ≤ k) (hij : i ≤ j) : ∀ {κ d R}, Fits χ w j k κ d R →
    Good ((tie (.classical χ) w i).force R) (Fits χ w j k κ d)
  | .atom, _, _, h => by rw [force_pure _ (.inl h.1)]; exact Good.pure h
  | .bool, _, _, h@⟨_, e, _⟩ => by rw [force_pure _ (.inl (by rw [e]; rfl))]; exact Good.pure h
  | .set _, _, _, h => by rw [force_pure _ (.inr h.isSet)]; exact Good.pure h
  | .fcn _, _, _, h => Fcn.force h hi hij

theorem FitsD.force {j k i} (hi : i ≤ k) (hij : i ≤ j) {κ x R} (h : FitsD χ w j k κ x R) :
    Good ((tie (.classical χ) w i).force R) (FitsD χ w j k κ x) :=
  let ⟨d, e, h⟩ := h; (h.force hi hij).imp fun _ h => ⟨d, e, h⟩

theorem FitsD.canon {j k κ x R} (h : FitsD χ w j k κ x R) : FitsD χ w j k κ x R.canon :=
  let ⟨d, e, h⟩ := h; ⟨d, e, h.canon⟩

theorem FitsD.mono {j k j' k' κ x R} (hb : Below j' k' j k) (h : FitsD χ w j k κ x R) : FitsD χ w j' k' κ x R :=
  let ⟨d, e, h⟩ := h; ⟨d, e, h.mono hb⟩

/-- A value as `d` says, with nothing kept unevaluated: those `=` to it
are those that represent `d`. -/
theorem Fits.feq : ∀ {κ j k d u}, Fits χ w j k κ d u → u.ground → ∀ v, (v.feq u = true ↔ Den.Rep κ v d)
  | .atom, _, _, _, _, ⟨ha, rfl⟩, _, v => feq_atom_iff ha v
  | .bool, _, _, _, _, ⟨b, rfl, hb⟩, _, v => by
    rw [feq_atom_iff rfl v]
    constructor
    · rintro rfl; exact ⟨b, rfl, hb⟩
    · rintro ⟨b', rfl, hb'⟩; rw [bool_of_iff (hb'.trans hb.symm)]
  | .set κ, _, _, _, u, h, hg, v => by
    obtain ⟨l, rfl⟩ := h.cases_set.resolve_right fun ⟨_, s, e⟩ => by subst e; simp [Val.ground] at hg
    have he := Fits.elems h
    have hgl := (ground_set l).1 hg
    constructor
    · intro hv
      cases v with
      | set x =>
        have hv := (feq_set x l).1 hv
        refine ⟨x, rfl, fun a ha => ?_, fun y hy => ?_⟩
        · obtain ⟨b, hb, hab⟩ := hv.1 a ha
          obtain ⟨y, hy, hF⟩ := he.1 b hb
          exact ⟨y, hy, (Fits.feq hF (hgl b hb) a).1 hab⟩
        · obtain ⟨b, hb, hF⟩ := he.2 y hy
          obtain ⟨a, ha, hab⟩ := hv.2 b hb
          exact ⟨a, ha, (Fits.feq hF (hgl b hb) a).1 hab⟩
      | _ => simp [Val.feq] at hv
    · rintro ⟨x, rfl, r1, r2⟩
      refine (feq_set x l).2 ⟨fun a ha => ?_, fun b hb => ?_⟩
      · obtain ⟨y, hy, hr⟩ := r1 a ha
        obtain ⟨b, hb, hF⟩ := he.2 y hy
        exact ⟨b, hb, (Fits.feq hF (hgl b hb) a).2 hr⟩
      · obtain ⟨y, hy, hF⟩ := he.1 b hb
        obtain ⟨a, ha, hr⟩ := r2 y hy
        exact ⟨a, ha, (Fits.feq hF (hgl b hb) a).2 hr⟩
  | .fcn κ, _, _, f, u, hF, hg, v => by
    have hF' : Fcn χ w _ _ _ _ u f.1 f.2 := hF
    obtain ⟨g, rfl, hgp, hc, -⟩ := hF'.2.resolve_right fun ⟨_, _, _, _, _, e, _⟩ => by subst e; simp [Val.ground] at hg
    have hgg := (ground_fcn g).1 hg
    have hk : ∀ q ∈ g, q.1.atom := fun q hq => hF.1 _ (hgp q.1 q.2 hq).1
    constructor
    · intro hv
      cases v with
      | fcn x =>
        obtain ⟨k1, k2, k3⟩ := (feq_fcn x g).1 hv
        refine ⟨x, rfl, fun q hq => ?_, fun a ha => ?_⟩
        · obtain ⟨q', hq', e⟩ := k1 q hq
          have e' := (feq_atom_iff (hk q' hq') _).1 e
          obtain ⟨hP, hF'⟩ := hgp q'.1 q'.2 hq'
          refine ⟨e' ▸ hP, e' ▸ hk q' hq', ?_⟩
          rw [e']
          exact (Fits.feq hF' (hgg q' hq').2 q.2).1 (k3 q hq q' hq' e)
        · obtain ⟨u, hu⟩ := hc a ha
          obtain ⟨q, hq, e⟩ := k2 (a, u) hu
          exact ⟨q, hq, (feq_atom_iff (hk _ hu) _).1 e⟩
      | _ => simp [Val.feq] at hv
    · rintro ⟨x, rfl, r1, r2⟩
      refine (feq_fcn x g).2 ⟨fun q hq => ?_, fun q' hq' => ?_, fun q hq q' hq' e => ?_⟩
      · obtain ⟨u, hu⟩ := hc q.1 (r1 q hq).1
        exact ⟨_, hu, (feq_atom_iff (hk _ hu) _).2 rfl⟩
      · obtain ⟨q, hq, e⟩ := r2 q'.1 (hgp q'.1 q'.2 hq').1
        exact ⟨q, hq, (feq_atom_iff (hk q' hq') _).2 e⟩
      · have e' := (feq_atom_iff (hk q' hq') _).1 e
        have hr := (r1 q hq).2.2
        rw [e'] at hr
        exact (Fits.feq (hgp q'.1 q'.2 hq').2 (hgg q' hq').2 q.2).2 hr

/-! ## `=` and `\in` -/

theorem eq_set_good (k) (hk : k ≤ N) {S T P Q} (hS : Atoms χ w N S P) (hT : Atoms χ w N T Q) :
    Good ((tie (.classical χ) w k).eq S T) (· = true ↔ ∀ v, P v ↔ Q v) := by
  cases k with
  | zero => exact Good.unknown
  | succ i => rw [tie_eq]; exact equal_good i (by omega) hS hT

/-- `=` of two values of a kind, at any depth, where it answers. -/
theorem Fits.eq_good {Lj Lk} : ∀ {κ} (k), k ≤ Lk → k ≤ Lj → EqAt χ w k (Fits χ w Lj Lk κ) (Den.eqv κ)
  | .atom, k, _, _, _, _, _, _, ⟨_, rfl⟩, ⟨hB, rfl⟩ => Ref.eq_good k hB _
  | .bool, k, _, _, _, _, _, _, ⟨a, e, ha⟩, ⟨b, e', hb⟩ => by
    subst e e'
    cases k with
    | zero => exact Good.unknown
    | succ j =>
      rw [tie_eq]
      exact Good.pure (by simp only [Den.eqv]; rw [← ha, ← hb]; cases a <;> cases b <;> simp)
  | .set κ, k, hk, hkj, S, T, A, B, hA, hB => by
    by_cases hκ : κ = .atom
    · subst hκ
      exact (eq_set_good k hkj hA hB).imp fun b hb => hb.trans (Den.eqv_set (κ := .atom)).symm
    obtain ⟨x, rfl⟩ := hA.cases_set.resolve_right fun h => hκ h.1
    obtain ⟨y, rfl⟩ := hB.cases_set.resolve_right fun h => hκ h.1
    have hx := Fits.elems hA
    have hy := Fits.elems hB
    cases k with
    | zero => exact Good.unknown
    | succ j =>
    rw [tie_eq]
    simp only [Ctx.equal_set]
    have heq : ∀ i < j, EqAt χ w i (Fits χ w Lj Lk κ) (Den.eqv κ) := fun i hi =>
      Fits.eq_good i (by omega) (by omega)
    have closed : ∀ {S : Den (.set κ)} y y', Den.eqv κ y y' → Den.mem κ S y' → Den.mem κ S y :=
      fun _ _ hE h => Den.mem_congr h (Den.eqv_symm hE)
    -- Each element of one in the other, as each member it is as says.
    have side : ∀ {x y S T}, Elems (Fits χ w Lj Lk κ) x (Den.mem κ S) → Elems (Fits χ w Lj Lk κ) y (Den.mem κ T) →
        ∀ q ∈ x.map fun u => ((tie (.classical χ) w j).mem u (.set y),
          ∀ d, Fits χ w Lj Lk κ d u → Den.mem κ S d → Den.mem κ T d),
        Good q.1 (· = true ↔ q.2) := by
      intro x y S T hx hy q hq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      obtain ⟨d0, q0, h0⟩ := hx.1 u hu
      exact fun kn => let ⟨b, e, hb⟩ := elems_mem j heq (Den.eqv_refl κ) hy closed h0 kn
        ⟨b, e, fun hb1 d hd _ => ((elems_mem j heq (Den.eqv_refl κ) hy closed hd).ok e).1 hb1,
          fun h => hb.2 (h d0 h0 q0)⟩
    have heqj : EqAt χ w j (Fits χ w Lj Lk κ) (Den.eqv κ) := Fits.eq_good j (by omega) (by omega)
    have := allOf_good (((if x.length == y.length || !(x.all Val.ground && y.all Val.ground) then pure true else do
        if ← allOf ((pairs x).map fun (u, v) => (! ·) <$> (tie (.classical χ) w j).eq u v)
        then (! ·) <$> allOf ((pairs y).map fun (u, v) => (! ·) <$> (tie (.classical χ) w j).eq u v)
        else pure true : M Bool),
        ((x.length == y.length || !(x.all Val.ground && y.all Val.ground)) = true ∨
          ¬ (Apart (Fits χ w Lj Lk κ) (Den.eqv κ) x ∧ Apart (Fits χ w Lj Lk κ) (Den.eqv κ) y))) ::
        ((x.map fun u => ((tie (.classical χ) w j).mem u (.set y),
        ∀ d, Fits χ w Lj Lk κ d u → Den.mem κ S d → Den.mem κ T d)) ++
        (y.map fun u => ((tie (.classical χ) w j).mem u (.set x),
          ∀ d, Fits χ w Lj Lk κ d u → Den.mem κ T d → Den.mem κ S d))))
      fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact sizes_good j heqj (fun u hu => let ⟨a, _, f⟩ := hx.1 u hu; ⟨a, f⟩)
            (fun u hu => let ⟨a, _, f⟩ := hy.1 u hu; ⟨a, f⟩)
        exact (List.mem_append.1 hq).elim (side hx hy q) (side hy hx q)
    simp only [List.map_cons, List.map_append, List.map_map] at this
    refine this.imp fun b hb => hb.trans (Iff.trans ?_ Den.eqv_set.symm)
    refine ⟨fun h d => ⟨fun hd => ?_, fun hd => ?_⟩, fun h q hq => ?_⟩
    · obtain ⟨u, hu, hA⟩ := hx.2 d hd
      exact h _ (.tail _ (List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩))) d hA hd
    · obtain ⟨u, hu, hA⟩ := hy.2 d hd
      exact h _ (.tail _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩))) d hA hd
    · rcases List.mem_cons.1 hq with rfl | hq
      · -- the same members: as many elements, where each is apart from the others
        by_cases hc : (x.length == y.length || !(x.all Val.ground && y.all Val.ground)) = true
        · exact .inl hc
        refine .inr fun ⟨px, py⟩ => hc ?_
        have g : (x.all Val.ground && y.all Val.ground) = true := by
          cases e : (x.all Val.ground && y.all Val.ground) <;> simp_all
        rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at g
        obtain ⟨gx, gy⟩ := g
        -- no two elements of one are as one element of the other is
        have le : ∀ {x y : List Val} {S T : Den (.set κ)}, (∀ u ∈ y, u.ground) →
            Apart (Fits χ w Lj Lk κ) (Den.eqv κ) x → Elems (Fits χ w Lj Lk κ) x (Den.mem κ S) →
            Elems (Fits χ w Lj Lk κ) y (Den.mem κ T) → (∀ d, Den.mem κ S d → Den.mem κ T d) →
            x.length ≤ y.length := fun gy px hx hy h =>
          pigeon (fun u v => ∃ a, Fits χ w Lj Lk κ a u ∧ Fits χ w Lj Lk κ a v)
            (pairwise_of_pairs fun p hp v hv ⟨a, fa, fav⟩ ⟨a', fa', fa'v⟩ =>
              px p hp a a' fa fa' (Fits.functional (gy v hv) fav fa'v))
            fun u hu => let ⟨a, ma, fa⟩ := hx.1 u hu; let ⟨v, hv, fv⟩ := hy.2 a (h a ma); ⟨v, hv, a, fa, fv⟩
        have := le gy px hx hy fun d => (h d).1
        have := le gx py hy hx fun d => (h d).2
        simp only [Bool.or_eq_true, beq_iff_eq]; exact .inl (by omega)
      rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
      · exact fun d _ hd => (h d).1 hd
      · exact fun d _ hd => (h d).2 hd
  | .fcn κ, k, hk, hkj, f, f', F, H, hF, hH => by
    have hF : Fcn χ w Lj Lk (Fits χ w Lj Lk κ) (Fits χ w (Lj - 1) (Lj - 1) κ) F f.1 f.2 := hF
    have hH : Fcn χ w Lj Lk (Fits χ w Lj Lk κ) (Fits χ w (Lj - 1) (Lj - 1) κ) H f'.1 f'.2 := hH
    cases k with
    | zero => exact Good.unknown
    | succ j =>
    rw [tie_eq]
    show Good _ (· = true ↔ (∀ v, f.1 v ↔ f'.1 v) ∧ ∀ v, f.1 v → Den.eqv κ (f.2 v) (f'.2 v))
    -- Each value against the other's at the same atom, once the domains agree.
    have at_ : ∀ {A B : Val → M Val}, (∀ v, f.1 v → Good (A v) (Fits χ w Lj Lk κ (f.2 v))) →
        (∀ v, f'.1 v → Good (B v) (Fits χ w Lj Lk κ (f'.2 v))) → (∀ v, f.1 v ↔ f'.1 v) → ∀ v, f.1 v →
        Good (A v >>= fun a => B v >>= fun b => (tie _ w j).eq a b) (· = true ↔ Den.eqv κ (f.2 v) (f'.2 v)) :=
      fun hA hB hPQ v hv => (hA v hv).bind fun _ ha => (hB v ((hPQ v).1 hv)).bind fun _ hb =>
        Fits.eq_good j (by omega) (by omega) _ _ _ _ ha hb
    -- Domains first: unequal, `false`; equal, the values decide.
    have dom : ∀ {r : M Bool} {SA SB}, Atoms χ w Lj SA f.1 → Atoms χ w Lj SB f'.1 → ((∀ v, f.1 v ↔ f'.1 v) →
          Good r (· = true ↔ ∀ v, f.1 v → Den.eqv κ (f.2 v) (f'.2 v))) →
        Good (do if !(← (tie _ w j).eq SA SB) then return false
                 r)
          (· = true ↔ (∀ v, f.1 v ↔ f'.1 v) ∧ ∀ v, f.1 v → Den.eqv κ (f.2 v) (f'.2 v)) :=
      fun hSA hSB hr => (eq_set_good j (by omega) hSA hSB).bind fun b hb => by
        cases b
        · exact Good.pure (by simp only [Bool.false_eq_true, false_iff] at hb ⊢; exact fun h => hb h.1)
        · exact (hr (hb.1 rfl)).imp fun c hc => hc.trans ⟨fun h => ⟨hb.1 rfl, h⟩, And.right⟩
    rcases hF.2 with ⟨x, rfl, hx, -⟩ | ⟨SA, _, _, _, _, rfl, hSA, -⟩ <;>
    rcases hH.2 with ⟨y, rfl, -⟩ | ⟨SB, _, _, _, _, rfl, hSB, -⟩
    · simp only [Ctx.equal]
      refine dom (atoms_set hF.1 hF.keys) (atoms_set hH.1 hH.keys) fun hPQ => ?_
      have := allOf_good (x.map fun p => (part ((tie _ w j).app (.fcn y) p.1) >>= (tie _ w j).eq p.2,
        Den.eqv κ (f.2 p.1) (f'.2 p.1))) fun q hq => by
        obtain ⟨⟨v, u⟩, hp, rfl⟩ := List.mem_map.1 hq
        obtain ⟨hv, hu⟩ := hx v u hp
        exact (soft_good (hH.app (i := j) (by omega) (by omega) ((hPQ v).1 hv))).bind fun _ hb =>
          Fits.eq_good j (by omega) (by omega) _ _ _ _ hu hb
      rw [List.map_map] at this
      refine this.imp fun b hb => hb.trans ⟨fun h v hv => ?_, fun h q hq => ?_⟩
      · obtain ⟨⟨_, u⟩, hp, rfl⟩ := List.mem_map.1 ((hF.keys v).2 hv)
        exact h _ (List.mem_map.2 ⟨_, hp, rfl⟩)
      · obtain ⟨⟨v, u⟩, hp, rfl⟩ := List.mem_map.1 hq
        exact h v (hx v u hp).1
    all_goals
      simp only [Ctx.equal, Val.isFcn, Bool.and_self, ite_true, Ctx.domain, pure_bind]
      first
      | exact dom (atoms_set hF.1 hF.keys) hSB fun hPQ => all_good (N := Lj) j (by omega) (atoms_set hF.1 hF.keys)
          (at_ (fun v hv => soft_good (hF.app (i := j) (by omega) (by omega) hv)) (fun v hv => soft_good (hH.app (i := j) (by omega) (by omega) hv)) hPQ)
      | exact dom hSA (atoms_set hH.1 hH.keys) fun hPQ => all_good (N := Lj) j (by omega) hSA
          (at_ (fun v hv => soft_good (hF.app (i := j) (by omega) (by omega) hv)) (fun v hv => soft_good (hH.app (i := j) (by omega) (by omega) hv)) hPQ)
      | exact dom hSA hSB fun hPQ => all_good (N := Lj) j (by omega) hSA
          (at_ (fun v hv => soft_good (hF.app (i := j) (by omega) (by omega) hv)) (fun v hv => soft_good (hH.app (i := j) (by omega) (by omega) hv)) hPQ)

/-- `v \in S` of a value of a kind and a set of it, where it answers. -/
theorem Fits.mem_good {Lj Lk κ} (i) (hi : i ≤ Lk) (hij : i ≤ Lj) {S y A B}
    (hA : Fits χ w Lj Lk κ y A) (hB : Fits χ w Lj Lk (.set κ) S B) :
    Good ((tie (.classical χ) w i).mem A B) (· = true ↔ Den.mem κ S y) := by
  rcases hB.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
  · exact elems_mem i (fun j _ => Fits.eq_good j (by omega) (by omega)) (Den.eqv_refl κ) (Fits.elems hB)
      (fun _ _ hE h => Den.mem_congr h (Den.eqv_symm hE)) hA
  · obtain ⟨-, rfl⟩ := hA
    exact Atoms.mem hB hij y

/-- Elements as the members of a predicate say are as those of the set it
holds of. -/
theorem Elems.closure {κ} {F : Den κ → Val → Prop} (hc : ∀ {y y' u}, F y' u → Den.eqv κ y y' → F y u)
    {l Q} (h : Elems F l Q) : Elems F l (Den.mem κ Q) :=
  ⟨fun u hu => let ⟨y, hy, hF⟩ := h.1 u hu; ⟨y, Den.mem_iff.2 ⟨y, hy, Den.eqv_refl κ y⟩, hF⟩,
   fun _ hy => let ⟨y', hy', e⟩ := Den.mem_iff.1 hy; let ⟨u, hu, hF⟩ := h.2 y' hy'; ⟨u, hu, hc hF e⟩⟩

/-- An enumerated set, its elements as the members of `Q` say. -/
theorem Fits.of_elems' {j k κ Q l} (h : Elems (Fits χ w j k κ) l Q) : Fits χ w j k (.set κ) Q (.set l) :=
  Fits.of_elems (Elems.closure (F := Fits χ w j k κ) (fun h e => Fits.congr (Den.eqv_symm e) h) h)

/-- `mkSet` of values as the members of `Q` say, as their set. -/
theorem fits_mkSet (n) (hn : n ≤ k) (hk : k ≤ j) {κ vs} {Q : Den κ → Prop}
    (h : Elems (Fits χ w j k κ) vs Q) : Good ((tie (.classical χ) w n).mkSet vs) (Fits χ w j k (.set κ) Q) :=
  (elems_mkSet n (Fits.eq_good n (by omega) (by omega))
    (fun h e => Fits.congr (Den.eqv_symm e) h) h).imp fun _ ⟨z, e, hz⟩ => e ▸ Fits.of_elems' hz

/-! ## Cardinality -/

open Classical in
/-- Values no two of which are of `=` members, each of members all `=`,
together of each member: as many as the set has. -/
theorem count_of_elems {κ} {F : Den κ → Val → Prop} {P : Den (.set κ)} {m : List Val}
    (hE : Elems F m (Den.mem κ P)) (hap : m.Pairwise fun u v => ∀ y y', F y u → F y' v → ¬ Den.eqv κ y' y)
    (hself : ∀ u ∈ m, ∀ y y', F y u → F y' u → Den.eqv κ y y') : Den.Count κ P m.length := by
  let pick : Val → Den κ := fun u => if h : ∃ y, Den.mem κ P y ∧ F y u then Classical.choose h else Den.none κ
  have hpick : ∀ u ∈ m, Den.mem κ P (pick u) ∧ F (pick u) u := fun u hu => by
    have h : ∃ y, Den.mem κ P y ∧ F y u := hE.1 u hu
    simp only [pick, dif_pos h]; exact Classical.choose_spec h
  refine ⟨m.map pick, by simp, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy; exact (hpick u hu).1
  · obtain ⟨u, hu, hF⟩ := hE.2 y hy
    exact ⟨pick u, List.mem_map.2 ⟨u, hu, rfl⟩, hself u hu y _ hF (hpick u hu).2⟩
  · exact List.pairwise_map.2 (hap.imp_of_mem fun hu hv h e =>
      h _ _ (hpick _ hu).2 (hpick _ hv).2 (Den.eqv_symm e))

/-- `Cardinality` of an enumerated set, where it answers: how many members. -/
theorem elems_card_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ P l}
    (hE : Elems (Fits χ w j k κ) l (Den.mem κ P)) :
    Good ((tie (.classical χ) w n).strict1 "Cardinality" (.set l)) fun R => ∃ m : Nat, R = .int m ∧ Den.Count κ P m := by
  have heq : EqAt χ w n (Fits χ w j k κ) (Den.eqv κ) := Fits.eq_good n (by omega) (by omega)
  have hv : ∀ u ∈ l, ∃ y, Fits χ w j k κ y u := fun u hu => let ⟨y, _, h⟩ := hE.1 u hu; ⟨y, h⟩
  show Good (do let m ← (tie (.classical χ) w n).distinct l
                let _ ← m.mapM fun u => (tie (.classical χ) w n).eq u u
                pure (Val.int m.length)) _
  refine ((distinct_elems n heq (fun h e => Fits.congr (Den.eqv_symm e) h) hv).and
    (distinct_apart_good n heq hv)).bind fun m ⟨⟨h1, h2⟩, hap⟩ => ?_
  have hE' : Elems (Fits χ w j k κ) m (Den.mem κ P) :=
    ⟨fun u hu => hE.1 u (h1 u hu), fun y hy => let ⟨v, hv, hF⟩ := hE.2 y hy; h2 v hv y hF⟩
  refine (mapM_good (Φ := fun u _ => ∀ y y', Fits χ w j k κ y u → Fits χ w j k κ y' u → Den.eqv κ y y')
    fun u hu => ?_).bind fun _ hz => Good.pure ⟨m.length, rfl, count_of_elems hE' hap fun u hu => ?_⟩
  · obtain ⟨y0, -, h0⟩ := hE'.1 u hu
    exact fun kn => let ⟨b, e, hb⟩ := heq _ _ _ _ h0 h0 kn
      ⟨b, e, fun y y' hy hy' => ((heq _ _ _ _ hy hy').ok e).1 (hb.2 (Den.eqv_refl κ y0))⟩
  · obtain ⟨_, -, h⟩ := hz.left u hu
    exact h

/-- `Cardinality` of a set of atoms kept unevaluated, where it answers. -/
theorem atoms_card_good (n) (hn : n ≤ N) {s P} (hA : Atoms χ w N (.lazy s) P) (hN : ∃ N0, Den.Count .atom P N0) :
    Good ((tie (.classical χ) w n).strict1 "Cardinality" (.lazy s)) fun R => ∃ m : Nat, R = .int m ∧ Den.Count .atom P m := by
  rw [cardinality_lazy hA.1 (hA.2.1 s rfl), tie_O]
  refine Good.map (Φ := Den.Count .atom P) ?_ fun m hm => ⟨m, rfl, hm⟩
  simp only [Oracle.classical]
  split
  · rename_i hd
    obtain ⟨hdm, hde⟩ := hd
    have hm : ∀ v, (tie (.classical χ) w n).mem v (.lazy s) = .ok true ↔ P v := fun v => by
      obtain ⟨b, e, hb⟩ := hA.mem hn v (hdm v); rw [e, ← hb]; simp
    have he : ∀ v u, P v → P u → ((tie (.classical χ) w n).eq v u = .ok true ↔ v = u) ∧
        ((tie (.classical χ) w n).eq v u = .ok false ↔ v ≠ u) := fun v u hv hu => by
      obtain ⟨b, e, hb⟩ := eq_good n (hA.2.2.1 u hu) v (hde v u ((hm v).2 hv) ((hm u).2 hu))
      rw [e]; cases b <;> simp_all
    split
    · rename_i h
      refine Good.pure ?_
      obtain ⟨l, hk, hin, hcov, hp⟩ := Classical.choose_spec h
      have hl : ∀ y ∈ l, P y := fun y hy => (hm y).1 (hin y hy)
      refine ⟨l, hk, hl, fun y hy => ?_, hp.imp_of_mem fun ha hb e => ((he _ _ (hl _ ha) (hl _ hb)).2.1 e)⟩
      obtain ⟨y', hy', e⟩ := hcov y ((hm y).2 hy)
      exact ⟨y', hy', (he y y' hy (hl y' hy')).1.1 e⟩
    · rename_i h
      exfalso; apply h
      obtain ⟨N0, ys, hk, hin, hcov, hp⟩ := hN
      exact ⟨N0, ys, hk, fun x hx => (hm x).2 (hin x hx), fun v hv =>
        let ⟨y', hy', e⟩ := hcov v ((hm v).1 hv); ⟨y', hy', (he v y' ((hm v).1 hv) (hin y' hy')).1.2 e⟩,
        hp.imp_of_mem fun ha hb hab => (he _ _ (hin _ ha) (hin _ hb)).2.2 hab⟩
  · exact Good.unknown

/-- `Cardinality` of a set of a kind with a number of members, where it answers. -/
theorem Fits.card_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ P A} (hA : Fits χ w j k (.set κ) P A)
    (hN : ∃ N0, Den.Count κ P N0) :
    Good ((tie (.classical χ) w n).strict1 "Cardinality" A) fun R => ∃ m : Nat, R = .int m ∧ Den.Count κ P m := by
  rcases hA.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
  · exact elems_card_good n hn hk (Fits.elems hA)
  · exact atoms_card_good n (by omega) hA hN

/-! ## UNION -/

theorem setLists_spec : ∀ {l : List Val} {ls : List (List Val)}, l.mapM setList = some ls →
    ∀ x, x ∈ ls.flatten ↔ ∃ m, Val.set m ∈ l ∧ x ∈ m
  | [], ls, h => by simp at h; subst h; simp
  | a :: l, ls, h => by
    rw [List.mapM_cons] at h
    cases a with
    | set m =>
      cases e : l.mapM setList with
      | none => simp [setList, e] at h
      | some bs =>
        simp [setList, e] at h; subst h
        intro x
        simp only [List.flatten_cons, List.mem_append, setLists_spec e x, List.mem_cons]
        constructor
        · rintro (h | ⟨m', h, hx⟩)
          · exact ⟨m, .inl rfl, h⟩
          · exact ⟨m', .inr h, hx⟩
        · rintro ⟨m', h | h, hx⟩
          · cases h; exact .inl hx
          · exact .inr ⟨m', h, hx⟩
    | _ => simp [setList] at h

theorem setLists_some : ∀ {l : List Val}, (∀ u ∈ l, ∃ m, u = .set m) → ∃ ls, l.mapM setList = some ls
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨m, rfl⟩ := h a (.head _)
    obtain ⟨bs, e⟩ := setLists_some fun u hu => h u (.tail _ hu)
    exact ⟨m :: bs, by rw [List.mapM_cons]; simp [setList, e]⟩

theorem setLists_set : ∀ {l : List Val} {ls : List (List Val)}, l.mapM setList = some ls →
    ∀ u ∈ l, ∃ m, u = .set m
  | [], _, _, _, h => nomatch h
  | a :: l, ls, h, u, hu => by
    rw [List.mapM_cons] at h
    cases a with
    | set m =>
      cases e : l.mapM setList with
      | none => simp [setList, e] at h
      | some bs =>
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨m, rfl⟩
        · exact setLists_set e u hu
    | _ => simp [setList] at h

/-- `UNION` of sets of atoms, some kept unevaluated. -/
theorem atoms_union {S : Den (.set (.set .atom))} {l : List Val}
    (hE : Elems (fun T u => Atoms χ w N u T) l (Den.mem (.set .atom) S)) :
    Atoms χ w N (.lazy (.union l)) fun v => ∃ T, Den.mem (.set .atom) S T ∧ Den.mem .atom T v := by
  refine ⟨rfl, fun _ h => by cases h; rfl, fun v ⟨T, hT, hv⟩ => ?_, (fun _ h => nomatch h), fun k hk v => ?_⟩
  · obtain ⟨T', hT', e⟩ := Den.mem_iff.1 hT
    obtain ⟨u, -, hu⟩ := hE.2 T' (Den.mem_iff.2 ⟨T', hT', Den.eqv_refl _ _⟩)
    exact hu.2.2.1 v (Den.eqv_set.1 e v |>.1 hv)
  · cases k with
    | zero => exact Good.unknown
    | succ i =>
      rw [tie_mem]
      show Good (anyOf (l.map ((tie (.classical χ) w i).mem v))) _
      have := anyOf_good (l.map fun u => ((tie (.classical χ) w i).mem v u,
        ∀ T, Atoms χ w N u T → T v)) fun q hq => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
          obtain ⟨T0, -, h0⟩ := hE.1 u hu
          exact fun kn => let ⟨b, e, hb⟩ := h0.mem (by omega) v kn
            ⟨b, e, fun hb1 T hT => ((hT.mem (by omega) v).ok e).1 hb1, fun h => hb.2 (h T0 h0)⟩
      simp only [List.map_map, Function.comp_def] at this
      refine fun kn => let ⟨b, e, hb⟩ := this kn; ⟨b, e, ?_⟩
      cases b
      · refine ⟨fun h => (nomatch h), ?_⟩
        rintro ⟨T, hT, hv⟩
        obtain ⟨T', hT', eT⟩ := Den.mem_iff.1 hT
        obtain ⟨u, hu, h'⟩ := hE.2 T' (Den.mem_iff.2 ⟨T', hT', Den.eqv_refl _ _⟩)
        have hf := anyOf_false e _ (List.mem_map.2 ⟨u, hu, rfl⟩)
        exact absurd (((h'.mem (by omega) v).ok hf).2 ((Den.eqv_set.1 eT v).1 hv)) Bool.false_ne_true
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        obtain ⟨_, hq, hall⟩ := hb.1 rfl
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
        obtain ⟨T0, hT0, h0⟩ := hE.1 u hu
        exact ⟨T0, hT0, hall T0 h0⟩

theorem strict1_union (c : Ctx) {l : List Val} (h : l.all Val.isSet = true) :
    c.strict1 "UNION" (.set l) = match l.mapM setList with
      | some ls => c.mkSet ls.flatten
      | none => pure (.lazy (.union l)) := by
  simp only [Ctx.strict1, asSet, h, pure_bind, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- `UNION S` of a set of sets: the members of its members. -/
theorem Fits.union_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ S A} (hA : Fits χ w j k (.set (.set κ)) S A) :
    Good ((tie (.classical χ) w n).strict1 "UNION" A)
      (Fits χ w j k (.set κ) fun y => ∃ T, Den.mem (.set κ) S T ∧ Den.mem κ T y) := by
  obtain ⟨l, rfl, hE⟩ := hA
  have hset : l.all Val.isSet = true := List.all_eq_true.2 fun u hu => let ⟨_, _, h⟩ := hE.1 u hu; h.isSet
  rw [strict1_union _ hset]
  split
  · rename_i ls e
    refine fits_mkSet n hn hk ⟨fun u hu => ?_, fun y ⟨T, hT, hy⟩ => ?_⟩
    · obtain ⟨m, hm, hu⟩ := (setLists_spec e u).1 hu
      obtain ⟨T, hT, hF⟩ := hE.1 _ hm
      obtain ⟨y, hy, hF'⟩ := (Fits.elems hF).1 u hu
      exact ⟨y, ⟨T, hT, hy⟩, hF'⟩
    · obtain ⟨u0, hu0, hF⟩ := hE.2 T hT
      obtain ⟨m, rfl⟩ := setLists_set e u0 hu0
      obtain ⟨u, hu, hF'⟩ := (Fits.elems hF).2 y hy
      exact ⟨u, (setLists_spec e u).2 ⟨m, hu0, hu⟩, hF'⟩
  · rename_i e
    by_cases hκ : κ = .atom
    · subst hκ
      exact Good.pure (atoms_union hE)
    · obtain ⟨ls, e'⟩ := setLists_some fun u hu =>
        let ⟨_, _, h⟩ := hE.1 u hu; h.cases_set.resolve_right fun h => hκ h.1
      rw [e'] at e; cases e

/-! ## SUBSET, for membership -/

/-- The subsets of a set of a kind, as denotations. -/
def Den.subsets {κ} (S : Den (.set κ)) : Den (.set (.set κ)) := fun T => ∀ y, Den.mem κ T y → Den.mem κ S y

variable (χ w) in
/-- `SUBSET S`'s value: enumerated, as its subsets say; or kept
unevaluated, of a value as `S` says. -/
def SubsetVal (j k : Nat) (κ : Kind) (S : Den (.set κ)) (R : Val) : Prop :=
  Fits χ w j k (.set (.set κ)) (Den.subsets S) R ∨ ∃ Sv, Fits χ w j k (.set κ) S Sv ∧ R = .lazy (.subset Sv)

theorem SubsetVal.canon {j k κ S R} (h : SubsetVal χ w j k κ S R) : SubsetVal χ w j k κ S R.canon := by
  rcases h with h | ⟨Sv, hS, rfl⟩
  · exact .inl h.canon
  · exact .inr ⟨Sv, hS, by unfold Val.canon; rfl⟩

open Classical in
/-- `SUBSET S` of a set of a kind. -/
theorem Fits.subset_good (n) {j k κ S Sv} (hS : Fits χ w j k (.set κ) S Sv) :
    Good ((tie (.classical χ) w n).strict1 "SUBSET" Sv) (SubsetVal χ w j k κ S) := by
  rcases hS.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
  · have hE := Fits.elems hS
    show Good (if l.length > 16 then pure (Val.lazy (.subset (.set l))) else pure (Val.set (pow l))) _
    split
    · exact Good.pure (.inr ⟨_, hS, rfl⟩)
    refine Good.pure (.inl (Fits.of_elems ⟨fun X hX => ?_, fun T hT => ?_⟩))
    · obtain ⟨sub, rfl, hsub⟩ := (pow_mem l X).1 hX
      let Q : Den (.set κ) := fun y => (∃ u ∈ sub, Fits χ w j k κ y u) ∧ Den.mem κ S y
      refine ⟨Q, Den.mem_iff.2 ⟨Q, fun y hy => ?_, Den.eqv_refl _ _⟩, Fits.of_elems ⟨fun u hu => ?_, fun y hy => ?_⟩⟩
      · obtain ⟨y', ⟨-, hy'⟩, e⟩ := Den.mem_iff.1 hy
        exact Den.mem_congr hy' (Den.eqv_symm e)
      · obtain ⟨y, hy, hF⟩ := hE.1 u (hsub.subset hu)
        exact ⟨y, Den.mem_iff.2 ⟨y, ⟨⟨u, hu, hF⟩, hy⟩, Den.eqv_refl _ _⟩, hF⟩
      · obtain ⟨y', ⟨⟨u, hu, hF⟩, -⟩, e⟩ := Den.mem_iff.1 hy
        exact ⟨u, hu, Fits.congr (Den.eqv_symm e) hF⟩
    · obtain ⟨T', hT', e⟩ := Den.mem_iff.1 hT
      let sub := l.filter fun u => decide (∃ y, Den.mem κ T y ∧ Fits χ w j k κ y u)
      refine ⟨.set sub, (pow_mem l _).2 ⟨sub, rfl, List.filter_sublist⟩, Fits.of_elems ⟨fun u hu => ?_, fun y hy => ?_⟩⟩
      · simpa [sub] using (List.mem_filter.1 hu).2
      · obtain ⟨u, hu, hF⟩ := hE.2 y (hT' y ((Den.eqv_set.1 e y).1 hy))
        exact ⟨u, List.mem_filter.2 ⟨hu, by simpa using ⟨y, hy, hF⟩⟩, hF⟩
  · show Good (if (Val.lazy s).isSet then pure (Val.lazy (.subset (.lazy s))) else _) _
    rw [if_pos hS.isSet]
    exact Good.pure (.inr ⟨_, hS, rfl⟩)

/-- `A \in SUBSET S`: `A` a subset of `S`. -/
theorem SubsetVal.mem_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ S T A R} (hA : Fits χ w j k (.set κ) T A)
    (hR : SubsetVal χ w j k κ S R) :
    Good ((tie (.classical χ) w n).mem A R) (· = true ↔ Den.mem (.set κ) (Den.subsets S) T) := by
  rcases hR with hR | ⟨Sv, hS, rfl⟩
  · exact Fits.mem_good n hn (by omega) hA hR
  · have iff : (∀ y, Den.mem κ T y → Den.mem κ S y) ↔ Den.mem (.set κ) (Den.subsets S) T :=
      ⟨fun h => Den.mem_iff.2 ⟨T, h, Den.eqv_refl _ _⟩, fun h => by
        obtain ⟨T', hT', e⟩ := Den.mem_iff.1 h
        exact fun y hy => hT' y ((Den.eqv_set.1 e y).1 hy)⟩
    refine Good.imp (Φ := fun b => b = true ↔ ∀ y, Den.mem κ T y → Den.mem κ S y) ?_ fun b hb => hb.trans iff
    cases n with
    | zero => exact Good.unknown
    | succ i =>
      rw [tie_mem]; unfold Ctx.member
      simp only [hA.isSet, ite_true, Ctx.subseteq]
      rcases hA.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
      · exact elems_all i (Fits.elems hA) fun u y hF _ => Fits.mem_good i (by omega) (by omega) hF hS
      · exact all_good i (by omega) hA fun v _ => Atoms.mem hS (by omega) v

/-! ## [S -> T], for membership -/

/-- One element of each list, in turn. -/
inductive Picks : List Val → List (List Val) → Prop
  | nil : Picks [] []
  | cons {v t f fs} : v ∈ f → Picks t fs → Picks (v :: t) (f :: fs)

/-- The tuples `tuples` enumerates: one element of each list, in turn. -/
theorem tuples_spec : ∀ {ls : List (List Val)} {ts}, Ctx.tuples ls = some ts → ∀ t, t ∈ ts ↔ Picks t ls
  | [], ts, h => by
    simp [Ctx.tuples] at h; subst h
    intro t; constructor
    · intro ht; rw [List.mem_singleton.1 ht]; exact .nil
    · intro ht; cases ht; exact .head _
  | f :: fs, ts, h => by
    simp only [Ctx.tuples] at h
    cases e : Ctx.tuples fs with
    | none => simp [e] at h
    | some rest =>
      simp only [e, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · cases h
        intro t
        simp only [List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨v, hv, r, hr, rfl⟩; exact .cons hv ((tuples_spec e r).1 hr)
        · intro ht
          cases ht with
          | cons hv hr => exact ⟨_, hv, _, (tuples_spec e _).2 hr, rfl⟩

theorem Den.mem_funs {κ S T} {g : Den (.fcn κ)} :
    Den.mem (.fcn κ) (Den.funs S T) g ↔ (∀ v, g.1 v ↔ S v) ∧ ∀ v, S v → Den.mem κ T (g.2 v) := by
  constructor
  · intro h
    obtain ⟨f, ⟨h1, h2⟩, e⟩ := Den.mem_iff.1 h
    exact ⟨fun v => (e.1 v).trans (h1 v), fun v hv =>
      Den.mem_congr (h2 v hv) (Den.eqv_symm (e.2 v ((e.1 v).2 ((h1 v).2 hv))))⟩
  · exact fun h => Den.mem_iff.2 ⟨g, h, Den.eqv_refl _ _⟩

theorem picks_map {f : Val → Val} {vs : List Val} : ∀ {l : List Val}, (∀ v ∈ l, f v ∈ vs) →
    Picks (l.map f) (l.map fun _ => vs)
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (picks_map fun v hv => h v (.tail _ hv))

theorem Picks.mem {vs : List Val} : ∀ {t l : List Val}, Picks t (l.map fun _ => vs) → ∀ u ∈ t, u ∈ vs
  | [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, .cons hv ht, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hv
    · exact Picks.mem ht u hu

theorem Picks.length {vs : List Val} : ∀ {t l : List Val}, Picks t (l.map fun _ => vs) → t.length = l.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ ht => by simp [Picks.length ht]

theorem zip_some {α β} : ∀ {l : List α} {t : List β} {v}, t.length = l.length → v ∈ l → ∃ u, (v, u) ∈ l.zip t
  | [], _, _, _, h => nomatch h
  | a :: l, b :: t, v, ht, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨b, .head _⟩
    · obtain ⟨u, hu⟩ := zip_some (by simpa using ht) hv; exact ⟨u, .tail _ hu⟩
  | _ :: _, [], _, ht, _ => by simp at ht

theorem zip_unique {α β} : ∀ {l : List α} {t : List β} {v u u'}, l.Nodup → (v, u) ∈ l.zip t → (v, u') ∈ l.zip t → u = u'
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | a :: l, b :: t, v, u, u', hn, h, h' => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h h'
    have ha := (List.nodup_cons.1 hn).1
    rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨e, rfl⟩ | h'
    · rfl
    · exact absurd (List.of_mem_zip h').1 ha
    · subst e; exact absurd (List.of_mem_zip h).1 ha
    · exact zip_unique (List.nodup_cons.1 hn).2 h h'

theorem zip_map_mem {f : Val → Val} : ∀ {l : List Val} {v u}, (v, u) ∈ l.zip (l.map f) → v ∈ l ∧ u = f v
  | [], _, _, h => by simp at h
  | a :: l, v, u, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨.head _, rfl⟩
    · obtain ⟨hv, rfl⟩ := zip_map_mem h; exact ⟨.tail _ hv, rfl⟩

theorem mem_zip_map {f : Val → Val} : ∀ {l : List Val} {v}, v ∈ l → (v, f v) ∈ l.zip (l.map f)
  | a :: l, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact .head _
    · exact .tail _ (mem_zip_map hv)

theorem picks_map' {f : Val → Val} {L : Val → List Val} : ∀ {l : List Val}, (∀ v ∈ l, f v ∈ L v) →
    Picks (l.map f) (l.map L)
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (picks_map' fun v hv => h v (.tail _ hv))

theorem Picks.zip {L : Val → List Val} : ∀ {t l : List Val}, Picks t (l.map L) → ∀ {v u}, (v, u) ∈ l.zip t → u ∈ L v
  | [], [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, .cons hv ht, _, _, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact hv
    · exact Picks.zip ht h

theorem Picks.length' {L : Val → List Val} : ∀ {t l : List Val}, Picks t (l.map L) → t.length = l.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ ht => by simp [Picks.length' ht]

theorem Den.mem_recs {κ keys Ts} {g : Den (.fcn κ)} :
    Den.mem (.fcn κ) (Den.recs keys Ts) g ↔ (∀ v, g.1 v ↔ v ∈ keys) ∧ ∀ v ∈ keys, Den.mem κ (Ts v) (g.2 v) := by
  constructor
  · intro h
    obtain ⟨f, ⟨h1, h2⟩, e⟩ := Den.mem_iff.1 h
    exact ⟨fun v => (e.1 v).trans (h1 v), fun v hv =>
      Den.mem_congr (h2 v hv) (Den.eqv_symm (e.2 v ((e.1 v).2 ((h1 v).2 hv))))⟩
  · exact fun h => Den.mem_iff.2 ⟨g, h, Den.eqv_refl _ _⟩

open Classical in
/-- The functions on `keys` (atoms, each once) whose value at each key is
an element of its list, as those whose value at each key is of its set say. -/
theorem fits_fcns {j k κ} {keys : List Val} {L : Val → List Val} {Ts : Val → Den (.set κ)} {ts : List (List Val)}
    (hat : ∀ v ∈ keys, v.atom) (hnd : keys.Nodup) (hE : ∀ v ∈ keys, Elems (Fits χ w j k κ) (L v) (Den.mem κ (Ts v)))
    (hts : ∀ t, t ∈ ts ↔ Picks t (keys.map L)) :
    Fits χ w j k (.set (.fcn κ)) (Den.recs keys Ts) (.set (ts.map fun t => .fcn (keys.zip t))) := by
  let pickDen : Val → Val → Den κ := fun v u =>
    if h : ∃ y, Den.mem κ (Ts v) y ∧ Fits χ w j k κ y u then Classical.choose h else Den.none κ
  have hpick : ∀ v ∈ keys, ∀ u ∈ L v, Den.mem κ (Ts v) (pickDen v u) ∧ Fits χ w j k κ (pickDen v u) u :=
    fun v hv u hu => by
      have h : ∃ y, Den.mem κ (Ts v) y ∧ Fits χ w j k κ y u := (hE v hv).1 u hu
      simp only [pickDen, h, ↓reduceDIte]; exact Classical.choose_spec h
  refine Fits.of_elems ⟨fun X hX => ?_, fun g hg => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hX
    have hp := (hts t).1 ht
    have hlen := hp.length'
    let G : Val → Den κ := fun v => if h : ∃ u, (v, u) ∈ keys.zip t then pickDen v (Classical.choose h) else Den.none κ
    have hG : ∀ v u, (v, u) ∈ keys.zip t → G v = pickDen v u := fun v u h => by
      have hx : ∃ u, (v, u) ∈ keys.zip t := ⟨u, h⟩
      simp only [G, hx, ↓reduceDIte]
      rw [zip_unique hnd (Classical.choose_spec hx) h]
    refine ⟨(fun v => v ∈ keys, G), Den.mem_recs.2 ⟨fun v => Iff.rfl, fun v hv => ?_⟩,
      hat, .inl ⟨_, rfl, fun v u h => ⟨(List.of_mem_zip h).1, ?_⟩, fun v hv => zip_some hlen hv,
        by rw [List.map_fst_zip (by omega)]; exact hnd⟩⟩
    · obtain ⟨u, hu⟩ := zip_some hlen hv
      show Den.mem κ (Ts v) (G v); rw [hG v u hu]; exact (hpick v hv u (hp.zip hu)).1
    · show Fits χ w j k κ (G v) u; rw [hG v u h]; exact (hpick v (List.of_mem_zip h).1 u (hp.zip h)).2
  · obtain ⟨hg1, hg2⟩ := Den.mem_recs.1 hg
    let pickVal : Val → Val := fun v =>
      if h : ∃ u ∈ L v, Fits χ w j k κ (g.2 v) u then Classical.choose h else .bool false
    have hval : ∀ v ∈ keys, pickVal v ∈ L v ∧ Fits χ w j k κ (g.2 v) (pickVal v) := fun v hv => by
      have h : ∃ u ∈ L v, Fits χ w j k κ (g.2 v) u := (hE v hv).2 _ (hg2 v hv)
      simp only [pickVal, h, ↓reduceDIte]; exact Classical.choose_spec h
    refine ⟨.fcn (keys.zip (keys.map pickVal)),
      List.mem_map.2 ⟨_, (hts _).2 (picks_map' fun v hv => (hval v hv).1), rfl⟩,
      fun v h => hat v ((hg1 v).1 h), .inl ⟨_, rfl, fun v u h => ?_, fun v hv => ⟨_, mem_zip_map ((hg1 v).1 hv)⟩,
        by rw [List.map_fst_zip (by simp)]; exact hnd⟩⟩
    obtain ⟨hv, rfl⟩ := zip_map_mem h
    exact ⟨(hg1 v).2 hv, (hval v hv).2⟩

variable (χ w) in
/-- `[S -> T]`'s value: enumerated, as the functions from `S` to `T` say;
or kept unevaluated, of values as `S` and `T` say. -/
def FunVal (j k : Nat) (κ : Kind) (S : Val → Prop) (T : Den (.set κ)) (R : Val) : Prop :=
  Fits χ w j k (.set (.fcn κ)) (Den.funs S T) R ∨
    ∃ A B, Fits χ w j k (.set .atom) S A ∧ Fits χ w j k (.set κ) T B ∧ R = .lazy (.funSet A B)

theorem FunVal.canon {j k κ S T R} (h : FunVal χ w j k κ S T R) : FunVal χ w j k κ S T R.canon := by
  rcases h with h | ⟨A, B, hA, hB, rfl⟩
  · exact .inl h.canon
  · exact .inr ⟨A, B, hA, hB, by unfold Val.canon; rfl⟩

open Classical in
/-- `[S -> T]` of a set of atoms and a set of a kind. -/
theorem Fits.funSet_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ S T A B} (hA : Fits χ w j k (.set .atom) S A)
    (hB : Fits χ w j k (.set κ) T B) : Good ((tie (.classical χ) w n).funSet A B) (FunVal χ w j k κ S T) := by
  have hat : ∀ v, S v → v.atom := hA.2.2.1
  unfold Ctx.funSet
  simp only [hA.isSet, hB.isSet, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  split
  · -- `[{} -> T]`: the function on nothing
    have hks : ∀ v, ¬ S v := fun v hv => by simpa using (hA.2.2.2.1 [] rfl v).2 hv
    let f0 : Den (.fcn κ) := ((fun _ => False, fun _ => Den.none κ) : (Val → Prop) × (Val → Den κ))
    refine Good.pure (.inl (Fits.of_elems ⟨fun X hX => ?_, fun g hg => ?_⟩))
    · rw [List.mem_singleton.1 hX]
      exact ⟨f0, Den.mem_funs.2 ⟨fun v => ⟨False.elim, fun h => hks v h⟩, fun v h => (hks v h).elim⟩,
        ⟨fun _ h => h.elim, .inl ⟨[], rfl, fun _ _ h => (nomatch h), fun _ h => h.elim, .nil⟩⟩⟩
    · have h1 := (Den.mem_funs.1 hg).1
      exact ⟨.fcn [], .head _, fun v h => (hks v ((h1 v).1 h)).elim,
        .inl ⟨[], rfl, fun _ _ h => (nomatch h), fun v h => (hks v ((h1 v).1 h)).elim, .nil⟩⟩
  · -- to the empty set, from a set with a member: none
    rename_i ks hne
    refine Good.pure (.inl (Fits.of_elems ⟨fun _ h => (nomatch h), fun g hg => ?_⟩))
    obtain ⟨v, hv⟩ : ∃ v, v ∈ ks := by cases ks with | nil => exact absurd rfl hne | cons a _ => exact ⟨a, .head _⟩
    obtain ⟨u, hu, -⟩ := (Fits.elems hB).2 _ ((Den.mem_funs.1 hg).2 v ((hA.2.2.2.1 ks rfl v).1 hv))
    exact nomatch hu
  · rename_i ks vs _ _
    have hks : ∀ v, v ∈ ks ↔ S v := hA.2.2.2.1 ks rfl
    have heqA : EqAt χ w n (Fits χ w j k .atom) (Den.eqv .atom) := Fits.eq_good n (by omega) (by omega)
    have hvk : ∀ u ∈ ks, ∃ y, Fits χ w j k .atom y u := fun u hu => ⟨u, hat u ((hks u).1 hu), rfl⟩
    refine ((distinct_elems n heqA (fun h e => Fits.congr (Den.eqv_symm e) h) hvk).and
      (distinct_apart_good n heqA hvk)).bind fun ks' ⟨⟨h1, h2⟩, hap⟩ => ?_
    have hks' : ∀ v, v ∈ ks' ↔ S v := fun v => ⟨fun hv => (hks v).1 (h1 v hv), fun hv => by
      obtain ⟨u, hu, hF⟩ := h2 v ((hks v).2 hv) v ⟨hat v hv, rfl⟩
      rw [hF.2]; exact hu⟩
    have hnd : ks'.Nodup := hap.imp_of_mem fun hu hv h e =>
      h _ _ ⟨hat _ ((hks' _).1 hu), rfl⟩ ⟨hat _ ((hks' _).1 hv), rfl⟩ e.symm
    have hE := Fits.elems hB
    split
    · rename_i ts e
      have h := fits_fcns (L := fun _ => vs) (Ts := fun _ => T) (fun v hv => hat v ((hks' v).1 hv)) hnd
        (fun _ _ => hE) (tuples_spec e)
      refine Good.pure (.inl (Fits.congr (Den.eqv_set.2 fun g => ?_) h))
      rw [Den.mem_recs, Den.mem_funs]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun v => (h1 v).trans (hks' v), fun v hv => h2 v ((hks' v).2 hv)⟩,
        fun ⟨h1, h2⟩ => ⟨fun v => (h1 v).trans (hks' v).symm, fun v hv => h2 v ((hks' v).1 hv)⟩⟩
    · exact Good.pure (.inr ⟨_, _, hA, hB, rfl⟩)
  · exact Good.pure (.inr ⟨_, _, hA, hB, rfl⟩)

theorem Fcn.isFcn {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (h : Fcn χ w j k V V' F P G) :
    F.isFcn = true := by
  rcases h.2 with ⟨g, rfl, -⟩ | ⟨S, x, e, ρ, σ, rfl, -⟩ <;> rfl

/-- `F \in [S -> T]`: `F` a function from `S` to `T`. -/
theorem FunVal.mem_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ S T g F R} (hF : Fits χ w j k (.fcn κ) g F)
    (hR : FunVal χ w j k κ S T R) :
    Good ((tie (.classical χ) w n).mem F R) (· = true ↔ Den.mem (.fcn κ) (Den.funs S T) g) := by
  rcases hR with hR | ⟨A, B, hA, hB, rfl⟩
  · exact Fits.mem_good n hn (by omega) hF hR
  cases n with
  | zero => exact Good.unknown
  | succ i =>
    have hF' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) F g.1 g.2 := hF
    rw [tie_mem]; unfold Ctx.member
    simp only [hF'.isFcn, Bool.not_true, Bool.false_eq_true, ite_false]
    refine hF'.domain.bind fun D hD => ?_
    refine (Fits.eq_good (κ := .set .atom) i (by omega) (by omega) g.1 S D A hD hA).bind fun b hb => ?_
    have hdom : Den.eqv (.set .atom) g.1 S ↔ ∀ v, g.1 v ↔ S v := by
      simp only [Den.eqv]
      exact ⟨fun h v => by simpa using h v, fun h d => by simp [h]⟩
    cases b
    · refine Good.pure ⟨fun h => (nomatch h), fun h => ?_⟩
      exact absurd (hb.2 (hdom.2 (Den.mem_funs.1 h).1)) Bool.false_ne_true
    · have h1 := hdom.1 (hb.1 rfl)
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have test : ∀ v, S v → Good (do (tie (.classical χ) w i).mem (← (tie (.classical χ) w i).app F v) B)
          (· = true ↔ Den.mem κ T (g.2 v)) := fun v hv =>
        (hF'.app (by omega) (by omega) ((h1 v).2 hv)).bind fun u hu => Fits.mem_good i (by omega) (by omega) hu hB
      have iff : (∀ v, S v → Den.mem κ T (g.2 v)) ↔ Den.mem (.fcn κ) (Den.funs S T) g :=
        ⟨fun h => Den.mem_funs.2 ⟨h1, h⟩, fun h => (Den.mem_funs.1 h).2⟩
      rcases hA.cases_set with ⟨l, rfl⟩ | ⟨-, s, rfl⟩
      · exact (elems_all i (Fits.elems hA) fun u y hF hy => by
          obtain ⟨-, rfl⟩ := hF
          exact test _ hy).imp fun c hc => hc.trans iff
      · exact (all_good i (by omega) hA fun v hv => test v hv).imp fun c hc => hc.trans iff

/-! ## Record sets, for membership -/

theorem setLists_eq : ∀ {l : List Val} {ls : List (List Val)}, l.mapM setList = some ls → l = ls.map .set
  | [], ls, h => by simp at h; subst h; rfl
  | a :: l, ls, h => by
    rw [List.mapM_cons] at h
    cases a with
    | set m =>
      cases e : l.mapM setList with
      | none => simp [setList, e] at h
      | some bs => simp [setList, e] at h; subst h; simp [setLists_eq e]
    | _ => simp [setList] at h

open Classical in
theorem exists_map_eq {α β : Type} [Inhabited β] : ∀ {keys : List α} {ls : List β}, keys.Nodup →
    ls.length = keys.length → ∃ L : α → β, keys.map L = ls
  | [], [], _, _ => ⟨fun _ => default, rfl⟩
  | a :: keys, b :: ls, hn, hl => by
    obtain ⟨L, hL⟩ := exists_map_eq (List.nodup_cons.1 hn).2 (by simpa using hl)
    refine ⟨fun v => if v = a then b else L v, ?_⟩
    simp only [List.map_cons, ite_true, List.cons.injEq, true_and]
    rw [← hL]
    exact List.map_congr_left fun v hv => if_neg fun e => (List.nodup_cons.1 hn).1 (by subst e; exact hv)
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

variable (χ w) in
/-- A record set's value: enumerated, as the records of its fields' sets
say; or kept unevaluated. -/
def RecVal (j k : Nat) (κ : Kind) (fs : List (String × Val)) (Ts : Val → Den (.set κ)) (R : Val) : Prop :=
  Fits χ w j k (.set (.fcn κ)) (Den.recs (fs.map fun p => Val.str p.1) Ts) R ∨ R = .lazy (.recordSet fs)

theorem RecVal.canon {j k κ fs Ts R} (h : RecVal χ w j k κ fs Ts R) : RecVal χ w j k κ fs Ts R.canon := by
  rcases h with h | rfl
  · exact .inl h.canon
  · exact .inr (by unfold Val.canon; rfl)

theorem strKeys_nodup {α : Type} {fs : List (String × α)} (hn : (fs.map Prod.fst).Nodup) : (fs.map fun p => Val.str p.1).Nodup := by
  rw [show (fs.map fun p => Val.str p.1) = (fs.map Prod.fst).map Val.str by simp]
  exact nodup_map (fun a b e => by cases e; rfl) hn

/-- A record set of fields each a set of a kind. -/
theorem Fits.recordSet_good {j k κ} {fs : List (String × Val)} {Ts : Val → Den (.set κ)} (hnd : (fs.map Prod.fst).Nodup)
    (hB : ∀ p ∈ fs, Fits χ w j k (.set κ) (Ts (.str p.1)) p.2) : Good (Ctx.recordSet fs) (RecVal χ w j k κ fs Ts) := by
  have hkn := strKeys_nodup hnd
  have hat : ∀ v ∈ fs.map (fun p => Val.str p.1), v.atom := fun v hv => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv; rfl
  have hall : (fs.map Prod.snd).all (·.isSet) = true := List.all_eq_true.2 fun f hf => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf; exact (hB p hp).isSet
  unfold Ctx.recordSet Ctx.product
  simp only [decide_eq_true hnd, hall, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · -- a field's set empty: none
    rename_i hany
    obtain ⟨f, hf, hf0⟩ := List.any_eq_true.1 hany
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    have h0 : p.2 = .set [] := by split at hf0 <;> first | rfl | (rename_i h; exact h) | cases hf0
    have hE := Fits.elems (h0 ▸ hB p hp)
    refine Good.pure (.inl (Fits.of_elems ⟨fun _ h => (nomatch h), fun g hg => ?_⟩))
    obtain ⟨u, hu, -⟩ := hE.2 _ ((Den.mem_recs.1 hg).2 _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    exact nomatch hu
  · split
    · rename_i ls hls
      split
      · rename_i ts e
        have hsets := setLists_eq hls
        have hlen : ls.length = (fs.map fun p => Val.str p.1).length := by
          simpa using (congrArg List.length hsets).symm
        obtain ⟨L, hL⟩ := exists_map_eq hkn hlen
        subst hL
        have hval : ∀ p ∈ fs, p.2 = .set (L (.str p.1)) := fun p hp => by
          simp [List.map_map, List.map_inj_left] at hsets; exact hsets p.1 p.2 hp
        have h := fits_fcns (Ts := Ts) hat hkn (fun v hv => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
          exact Fits.elems (hval p hp ▸ hB p hp)) (tuples_spec e)
        have key : ∀ f : Val → Val, (∀ t ∈ ts, f (tuple t) = .fcn ((fs.map fun p => Val.str p.1).zip t)) →
            (ts.map tuple).map f = ts.map fun t => .fcn ((fs.map fun p => Val.str p.1).zip t) := fun f hf => by
          rw [List.map_map]; exact List.map_congr_left fun t ht => hf t ht
        simp only [pure_bind]
        rw [key _ fun t ht => ?_]
        · exact Good.pure (.inl h)
        have hl := ((tuples_spec e t).1 ht).length'
        simp only [tuple]
        rw [List.map_snd_zip (by simp [hl])]
      · simp only [pure_bind]; exact Good.pure (.inr rfl)
    · simp only [pure_bind]; exact Good.pure (.inr rfl)

/-- `F \in [f1 : S1, ...]`: `F` a record whose fields are as the sets say. -/
theorem RecVal.mem_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ fs Ts g F R}
    (hB : ∀ p ∈ fs, Fits χ w j k (.set κ) (Ts (.str p.1)) p.2) (hF : Fits χ w j k (.fcn κ) g F)
    (hR : RecVal χ w j k κ fs Ts R) :
    Good ((tie (.classical χ) w n).mem F R) (· = true ↔ Den.mem (.fcn κ) (Den.recs (fs.map fun p => Val.str p.1) Ts) g) := by
  rcases hR with hR | rfl
  · exact Fits.mem_good n hn (by omega) hF hR
  cases n with
  | zero => exact Good.unknown
  | succ i =>
    have hF' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) F g.1 g.2 := hF
    rw [tie_mem]; unfold Ctx.member
    refine (hF'.force' (by omega) (by omega)).bind fun F' ⟨hF'', hf⟩ => ?_
    split
    · rename_i g' _
      have hdom : Fits χ w j k (.set .atom) g.1 (.set (g'.map Prod.fst)) := atoms_set hF''.1 hF''.keys
      have hkeys : Fits χ w j k (.set .atom) (· ∈ fs.map fun p => Val.str p.1) (.set (fs.map fun p => Val.str p.1)) := by
        refine atoms_set (fun v hv => ?_) fun _ => Iff.rfl
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv; rfl
      refine (Fits.eq_good (κ := .set .atom) i (by omega) (by omega) _ _ _ _ hdom (by simpa using hkeys)).bind fun b hb => ?_
      have hd : ∀ X : Val → Prop, Den.eqv (.set .atom) g.1 X ↔ ∀ v, g.1 v ↔ X v := fun X => by
        simp only [Den.eqv]
        exact ⟨fun h v => by simpa using h v, fun h d => by simp [h]⟩
      cases b
      · refine Good.pure ⟨fun h => (nomatch h), fun h => ?_⟩
        exact absurd (hb.2 ((hd _).2 (by simpa using (Den.mem_recs.1 h).1))) Bool.false_ne_true
      · have h1 : ∀ v, g.1 v ↔ v ∈ fs.map fun p => Val.str p.1 := by simpa using (hd _).1 (hb.1 rfl)
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have := allOf_good (fs.map fun p => ((do (tie (.classical χ) w i).mem (← (tie (.classical χ) w i).app (.fcn g') (.str p.1)) p.2),
            Den.mem κ (Ts (.str p.1)) (g.2 (.str p.1)))) fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
          exact (hF''.app (by omega) (by omega) ((h1 _).2 (List.mem_map.2 ⟨p, hp, rfl⟩))).bind
            fun u hu => Fits.mem_good i (by omega) (by omega) hu (hB p hp)
        rw [List.map_map] at this
        refine this.imp fun c hc => hc.trans ?_
        rw [Den.mem_recs, List.forall_mem_map]
        exact ⟨fun h => ⟨h1, fun v hv => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact h p hp⟩,
          fun h p hp => h.2 _ (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
    · rename_i hne
      exact hF''.notFcn hf fun g' e => hne g' e

/-! ## Products, for membership -/

theorem mapM_option_spec {α β : Type} {f : α → Option β} : ∀ {l : List α} {l'}, l.mapM f = some l' →
    l'.length = l.length ∧ ∀ p ∈ l.zip l', f p.1 = some p.2
  | [], l', h => by simp at h; subst h; simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ea : f a with
    | none => simp [ea] at h
    | some b =>
      cases el : l.mapM f with
      | none => simp [ea, el] at h
      | some bs =>
        simp [ea, el] at h; subst h
        obtain ⟨h1, h2⟩ := mapM_option_spec el
        refine ⟨by simp [h1], fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ea
        · exact h2 p hp

theorem mapM_option_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) →
    ∃ l', l.mapM f = some l'
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, eb⟩ := h a (.head _)
    obtain ⟨bs, e⟩ := mapM_option_some fun x hx => h x (.tail _ hx)
    exact ⟨b :: bs, by rw [List.mapM_cons]; simp [eb, e]⟩

theorem mem_zip_zip {α β γ : Type} : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ} {a b c},
    (a, (b, c)) ∈ l₁.zip (l₂.zip l₃) → (a, b) ∈ l₁.zip l₂ ∧ (a, c) ∈ l₁.zip l₃
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, _, _, _, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨.head _, .head _⟩
    · obtain ⟨h1, h2⟩ := mem_zip_zip h; exact ⟨.tail _ h1, .tail _ h2⟩

theorem mem_keys {n v} : v ∈ keys n ↔ ∃ i < n, v = .int ((i + 1 : Nat) : Int) := by
  simp only [keys, List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩⟩

theorem keys_inj {m n} (h : ∀ v, v ∈ keys m ↔ v ∈ keys n) : m = n := by
  have top : ∀ {a b}, (∀ v, v ∈ keys a → v ∈ keys b) → a ≤ b := fun {a b} hab => by
    refine Nat.le_of_not_lt fun hlt => ?_
    obtain ⟨i, hi, e⟩ := mem_keys.1 (hab (.int ((b + 1 : Nat) : Int)) (mem_keys.2 ⟨b, hlt, rfl⟩))
    simp only [Val.int.injEq] at e; omega
  exact Nat.le_antisymm (top fun v => (h v).1) (top fun v => (h v).2)

/-- A sequence `seq?` reads: its pairs are those of `1..n` in turn. -/
theorem seq?_spec {g l} (h : (Val.fcn g).seq? = some l) : l.length = g.length ∧ ∀ p ∈ (keys l.length).zip l, p ∈ g := by
  simp only [Val.seq?] at h
  obtain ⟨h1, h2⟩ := mapM_option_spec h
  simp only [List.length_range] at h1
  rw [← h1] at h2
  refine ⟨h1, fun p hp => ?_⟩
  simp only [keys, List.zip_map_left, List.mem_map] at hp
  obtain ⟨⟨i, x⟩, hix, rfl⟩ := hp
  have e := h2 _ hix
  simp only [Option.map_eq_some_iff] at e
  obtain ⟨q, hq, rfl⟩ := e
  have hp := List.find?_some hq
  have hi : i < l.length := List.mem_range.1 (List.of_mem_zip hix).1
  obtain ⟨k, u⟩ := q
  cases k with
  | int j =>
    simp only [beq_iff_eq] at hp
    subst hp
    simpa using List.mem_of_find?_eq_some hq
  | _ => simp at hp

theorem find?_map_some {α β : Type} {p : α → Bool} {f : α → β} {l : List α} {a} (ha : a ∈ l) (hp : p a = true) :
    ∃ b, (l.find? p).map f = some b := by
  cases hr : l.find? p with
  | some r => exact ⟨f r, rfl⟩
  | none => exact absurd hp (List.find?_eq_none.1 hr a ha)

/-- A function on exactly `1..n` is a sequence. -/
theorem seq?_some {g n} (hn : (g.map Prod.fst).Nodup) (hk : ∀ v, v ∈ g.map Prod.fst ↔ v ∈ keys n) :
    ∃ l, (Val.fcn g).seq? = some l := by
  simp only [Val.seq?]
  have hlen : g.length = n := by
    simpa [keys] using ((List.perm_ext_iff_of_nodup hn (keys_nodup n)).2 hk).length_eq
  refine mapM_option_some fun i hi => ?_
  have hin : Val.int ((i + 1 : Nat) : Int) ∈ g.map Prod.fst :=
    (hk _).2 (mem_keys.2 ⟨i, hlen ▸ List.mem_range.1 hi, rfl⟩)
  obtain ⟨⟨k, u⟩, hq, e⟩ := List.mem_map.1 hin
  simp only at e; subst e
  exact find?_map_some hq (by simp)

/-- The keys of a sequence `seq?` reads, each once: `1..n`. -/
theorem seq?_keys {g l} (hn : (g.map Prod.fst).Nodup) (h : (Val.fcn g).seq? = some l) :
    ∀ v, v ∈ g.map Prod.fst ↔ v ∈ keys l.length := by
  obtain ⟨h1, h2⟩ := seq?_spec h
  have sub : ∀ v ∈ keys l.length, v ∈ g.map Prod.fst := fun v hv => by
    obtain ⟨x, hx⟩ := mem_zip_left (l' := l) (by simp [keys]) hv
    exact List.mem_map.2 ⟨_, h2 _ hx, rfl⟩
  refine fun v => ⟨fun hv => Classical.byContradiction fun hv' => ?_, sub v⟩
  have := pigeon (· = ·) (x := v :: keys l.length) (y := g.map Prod.fst)
    (List.pairwise_cons.2 ⟨fun u hu w _ e e' => hv' (e ▸ e'.symm ▸ hu), (keys_nodup _).imp fun hne w _ e e' => hne (e.trans e'.symm)⟩)
    fun u hu => ⟨u, by rcases List.mem_cons.1 hu with rfl | hu; exact hv; exact sub u hu, rfl⟩
  simp only [List.length_cons, keys, List.length_map, List.length_range, h1] at this
  omega

variable (χ w) in
/-- A product's value: enumerated, as the tuples of its factors say; or
kept unevaluated. -/
def ProdVal (j k : Nat) (κ : Kind) (fs : List Val) (Ts : Val → Den (.set κ)) (R : Val) : Prop :=
  Fits χ w j k (.set (.fcn κ)) (Den.recs (keys fs.length) Ts) R ∨ R = .lazy (.product fs)

theorem ProdVal.canon {j k κ fs Ts R} (h : ProdVal χ w j k κ fs Ts R) : ProdVal χ w j k κ fs Ts R.canon := by
  rcases h with h | rfl
  · exact .inl h.canon
  · exact .inr (by unfold Val.canon; rfl)

/-- A product of sets of a kind. -/
theorem Fits.product_good {j k κ} {fs : List Val} {Ts : Val → Den (.set κ)}
    (hB : ∀ p ∈ (keys fs.length).zip fs, Fits χ w j k (.set κ) (Ts p.1) p.2) :
    Good (Ctx.product fs) (ProdVal χ w j k κ fs Ts) := by
  have hkl : (keys fs.length).length = fs.length := by simp [keys]
  have hall : fs.all (·.isSet) = true := List.all_eq_true.2 fun f hf => by
    obtain ⟨v, hv⟩ := mem_zip_right hkl.symm hf
    exact (hB _ hv).isSet
  unfold Ctx.product
  simp only [hall, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · -- a factor empty: none
    rename_i hany
    obtain ⟨f, hf, hf0⟩ := List.any_eq_true.1 hany
    have h0 : f = .set [] := by split at hf0 <;> first | rfl | cases hf0
    subst h0
    obtain ⟨v, hv⟩ := mem_zip_right hkl.symm hf
    have hE := Fits.elems (hB _ hv)
    refine Good.pure (.inl (Fits.of_elems ⟨fun _ h => (nomatch h), fun g hg => ?_⟩))
    obtain ⟨u, hu, -⟩ := hE.2 _ ((Den.mem_recs.1 hg).2 _ (List.of_mem_zip hv).1)
    exact nomatch hu
  · split
    · rename_i ls hls
      split
      · rename_i ts e
        have hsets := setLists_eq hls
        have hlen : ls.length = (keys fs.length).length := by rw [hkl, hsets, List.length_map]
        obtain ⟨L, hL⟩ := exists_map_eq (keys_nodup _) hlen
        subst hL
        have h := fits_fcns (Ts := Ts) (fun v hv => keys_atom hv) (keys_nodup _) (fun v hv => by
          have hm : (v, Val.set (L v)) ∈ (keys fs.length).zip fs := by
            have := mem_zip_map (f := Val.set ∘ L) hv
            rw [List.map_map] at hsets
            rwa [← hsets] at this
          exact Fits.elems (hB _ hm)) (tuples_spec e)
        refine Good.pure (.inl ?_)
        rw [show ts.map tuple = ts.map fun t => .fcn ((keys fs.length).zip t) from
          List.map_congr_left fun t ht => by
            rw [tuple_keys, ((tuples_spec e t).1 ht).length', hkl]]
        exact h
      · exact Good.pure (.inr rfl)
    · exact Good.pure (.inr rfl)

/-- `F \in S1 \X ... \X Sn`: `F` a tuple whose elements are as the sets say. -/
theorem ProdVal.mem_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ fs Ts g F R}
    (hB : ∀ p ∈ (keys fs.length).zip fs, Fits χ w j k (.set κ) (Ts p.1) p.2) (hF : Fits χ w j k (.fcn κ) g F)
    (hR : ProdVal χ w j k κ fs Ts R) :
    Good ((tie (.classical χ) w n).mem F R) (· = true ↔ Den.mem (.fcn κ) (Den.recs (keys fs.length) Ts) g) := by
  rcases hR with hR | rfl
  · exact Fits.mem_good n hn (by omega) hF hR
  cases n with
  | zero => exact Good.unknown
  | succ i =>
    have hF' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) F g.1 g.2 := hF
    rw [tie_mem]; unfold Ctx.member
    refine (hF'.force' (by omega) (by omega)).bind fun F' ⟨hF'', hf⟩ => ?_
    have notRec : ∀ m, m ≠ fs.length → (∀ v, g.1 v ↔ v ∈ keys m) → ¬ Den.mem (.fcn κ) (Den.recs (keys fs.length) Ts) g :=
      fun m hm h1 h => hm (keys_inj fun v => ((h1 v).symm.trans ((Den.mem_recs.1 h).1 v)))
    rcases hF''.2 with ⟨g', rfl, hg, hc, hgn⟩ | ⟨S, x, e, ρ, σ, rfl, -⟩
    · have hdom : ∀ v, g.1 v ↔ v ∈ g'.map Prod.fst := fun v => (hF''.keys v).symm
      split
      · rename_i l hl
        have hk' : ∀ v, g.1 v ↔ v ∈ keys l.length := fun v => (hdom v).trans (seq?_keys hgn hl v)
        split
        · rename_i hlen
          have hlen : l.length = fs.length := by simpa using hlen
          have hL : (keys l.length).length = l.length := by simp [keys]
          have := allOf_good (((keys l.length).zip (l.zip fs)).map fun q =>
              ((tie (.classical χ) w i).mem q.2.1 q.2.2, Den.mem κ (Ts q.1) (g.2 q.1))) fun q hq => by
            obtain ⟨⟨v, x, B⟩, hvxB, rfl⟩ := List.mem_map.1 hq
            obtain ⟨h1, h2⟩ := mem_zip_zip hvxB
            have hx := (hg v x ((seq?_spec hl).2 _ h1)).2
            exact Fits.mem_good i (by omega) (by omega) hx (hB _ (by rw [← hlen]; exact h2))
          rw [List.map_map] at this
          rw [show (l.zip fs).map (fun x => (tie (.classical χ) w i).mem x.1 x.2) =
              ((keys l.length).zip (l.zip fs)).map (Prod.fst ∘ fun q =>
                ((tie (.classical χ) w i).mem q.2.1 q.2.2, Den.mem κ (Ts q.1) (g.2 q.1))) by
            have hsnd : ((keys l.length).zip (l.zip fs)).map Prod.snd = l.zip fs :=
              List.map_snd_zip (by simp [keys, hlen])
            conv => lhs; rw [← hsnd]
            rw [List.map_map]; rfl]
          refine this.imp fun c hc => hc.trans ?_
          rw [Den.mem_recs, List.forall_mem_map]
          have hfst : ((keys l.length).zip (l.zip fs)).map Prod.fst = keys l.length :=
            List.map_fst_zip (by simp [keys, hlen])
          constructor
          · intro h
            refine ⟨fun v => (hk' v).trans (by rw [hlen]), fun v hv => ?_⟩
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hfst.symm ▸ (hlen ▸ hv : v ∈ keys l.length))
            exact h q hq
          · exact fun h q hq => h.2 _ (hlen ▸ hfst ▸ List.mem_map_of_mem hq)
        · rename_i hlen
          refine Good.pure ⟨fun h => (nomatch h), fun h => absurd h (notRec _ (by simpa using hlen) hk')⟩
      · rename_i hl
        rw [notFcn_fcn]
        refine Good.pure ⟨fun h => (nomatch h), fun h => ?_⟩
        obtain ⟨l, hl'⟩ := seq?_some hgn fun v => (hdom v).symm.trans ((Den.mem_recs.1 h).1 v)
        exact absurd hl' (by rw [hl]; simp)
    · simp only [Val.seq?]
      exact hF''.notFinite hf fun g' e => nomatch e

/-! ## Seq(S), for membership -/

theorem Den.mem_seqs {κ S} {g : Den (.fcn κ)} :
    Den.mem (.fcn κ) (fun f => ∃ n, Den.recs (keys n) (fun _ => S) f) g ↔
      ∃ n, Den.mem (.fcn κ) (Den.recs (keys n) (fun _ => S)) g := by
  constructor
  · intro h
    obtain ⟨f, ⟨n, hf⟩, e⟩ := Den.mem_iff.1 h
    exact ⟨n, Den.mem_iff.2 ⟨f, hf, e⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨f, hf, e⟩ := Den.mem_iff.1 h
    exact Den.mem_iff.2 ⟨f, ⟨n, hf⟩, e⟩

variable (χ w) in
/-- `Seq(S)`'s value: enumerated, as the sequences of `S` say (`S`
empty); or kept unevaluated. -/
def SeqVal (j k : Nat) (κ : Kind) (S : Den (.set κ)) (R : Val) : Prop :=
  Fits χ w j k (.set (.fcn κ)) (fun f => ∃ n, Den.recs (keys n) (fun _ => S) f) R ∨
    ∃ B, Fits χ w j k (.set κ) S B ∧ R = .lazy (.seq B)

theorem SeqVal.canon {j k κ S R} (h : SeqVal χ w j k κ S R) : SeqVal χ w j k κ S R.canon := by
  rcases h with h | ⟨B, hB, rfl⟩
  · exact .inl h.canon
  · exact .inr ⟨B, hB, by unfold Val.canon; rfl⟩

/-- `Seq(S)` of a set of a kind. -/
theorem Fits.seq_good (n) {κ S B} (hB : Fits χ w j k (.set κ) S B) :
    Good ((tie (.classical χ) w n).strict1 "Seq" B) (SeqVal χ w j k κ S) := by
  simp only [Ctx.strict1]
  split
  · -- `Seq({})`: the empty sequence alone
    have hE := Fits.elems hB
    let f0 : Den (.fcn κ) := ((fun _ => False, fun _ => Den.none κ) : (Val → Prop) × (Val → Den κ))
    refine Good.pure (.inl (Fits.of_elems ⟨fun X hX => ?_, fun g hg => ?_⟩))
    · rw [List.mem_singleton.1 hX]
      refine ⟨f0, Den.mem_seqs.2 ⟨0, Den.mem_recs.2 ⟨fun v => ⟨False.elim, fun h => nomatch h⟩,
        fun v h => nomatch h⟩⟩, fun _ h => h.elim, .inl ⟨[], rfl, fun _ _ h => (nomatch h), fun _ h => h.elim, .nil⟩⟩
    · obtain ⟨m, hm⟩ := Den.mem_seqs.1 hg
      obtain ⟨h1, h2⟩ := Den.mem_recs.1 hm
      have hm0 : ∀ v, ¬ v ∈ keys m := fun v hv => by
        obtain ⟨u, hu, -⟩ := hE.2 _ (h2 v hv); exact nomatch hu
      exact ⟨tuple [], .head _, fun v h => (hm0 v ((h1 v).1 h)).elim,
        .inl ⟨[], rfl, fun _ _ h => (nomatch h), fun v h => (hm0 v ((h1 v).1 h)).elim, .nil⟩⟩
  · simp only [hB.isSet, ite_true]
    exact Good.pure (.inr ⟨B, hB, rfl⟩)

/-- `F \in Seq(S)`: `F` a sequence of members of `S`. -/
theorem SeqVal.mem_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ S g F R} (hF : Fits χ w j k (.fcn κ) g F)
    (hR : SeqVal χ w j k κ S R) :
    Good ((tie (.classical χ) w n).mem F R) (· = true ↔ Den.mem (.fcn κ) (fun f => ∃ n, Den.recs (keys n) (fun _ => S) f) g) := by
  rcases hR with hR | ⟨B, hB, rfl⟩
  · exact Fits.mem_good n hn (by omega) hF hR
  cases n with
  | zero => exact Good.unknown
  | succ i =>
    have hF' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) F g.1 g.2 := hF
    rw [tie_mem]; unfold Ctx.member
    refine (hF'.force' (by omega) (by omega)).bind fun F' ⟨hF'', hf⟩ => ?_
    rcases hF''.2 with ⟨g', rfl, hg, hc, hgn⟩ | ⟨S', x, e, ρ, σ, rfl, -⟩
    · have hdom : ∀ v, g.1 v ↔ v ∈ g'.map Prod.fst := fun v => (hF''.keys v).symm
      split
      · rename_i l hl
        have hk' : ∀ v, g.1 v ↔ v ∈ keys l.length := fun v => (hdom v).trans (seq?_keys hgn hl v)
        have hL : (keys l.length).length = l.length := by simp [keys]
        have := allOf_good (((keys l.length).zip l).map fun q =>
            ((tie (.classical χ) w i).mem q.2 B, Den.mem κ S (g.2 q.1))) fun q hq => by
          obtain ⟨⟨v, x⟩, hvx, rfl⟩ := List.mem_map.1 hq
          exact Fits.mem_good i (by omega) (by omega) (hg v x ((seq?_spec hl).2 _ hvx)).2 hB
        rw [List.map_map] at this
        rw [show l.map (fun x => (tie (.classical χ) w i).mem x B) =
            ((keys l.length).zip l).map (Prod.fst ∘ fun q =>
              ((tie (.classical χ) w i).mem q.2 B, Den.mem κ S (g.2 q.1))) by
          have hsnd : ((keys l.length).zip l).map Prod.snd = l := List.map_snd_zip (by simp [keys])
          conv => lhs; rw [← hsnd]
          rw [List.map_map]; rfl]
        refine this.imp fun c hc => hc.trans ?_
        rw [Den.mem_seqs, List.forall_mem_map]
        have hfst : ((keys l.length).zip l).map Prod.fst = keys l.length := List.map_fst_zip (by simp [keys])
        constructor
        · intro h
          refine ⟨l.length, Den.mem_recs.2 ⟨hk', fun v hv => ?_⟩⟩
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hfst.symm ▸ hv)
          exact h q hq
        · rintro ⟨m, hm⟩ q hq
          obtain ⟨h1, h2⟩ := Den.mem_recs.1 hm
          have e := keys_inj fun v => (h1 v).symm.trans (hk' v)
          subst e
          exact h2 _ (hfst ▸ List.mem_map_of_mem hq)
      · rename_i hl
        rw [notFcn_fcn]
        refine Good.pure ⟨fun h => (nomatch h), fun h => ?_⟩
        obtain ⟨m, hm⟩ := Den.mem_seqs.1 h
        obtain ⟨l, hl'⟩ := seq?_some hgn fun v => (hdom v).symm.trans ((Den.mem_recs.1 hm).1 v)
        exact absurd hl' (by rw [hl]; simp)
    · simp only [Val.seq?]
      exact hF''.notFinite hf fun g' e => nomatch e

/-! ## Sequences -/

theorem Den.lenN_eq {κ} {g : Den (.fcn κ)} {n} (h : g.IsSeq n) : g.lenN = n := by
  have he : ∃ n, g.IsSeq n := ⟨n, h⟩
  simp only [Den.lenN, he, ↓reduceDIte]
  exact keys_inj fun v => ((Classical.choose_spec he) v).symm.trans (h v)

theorem keys_succ (n : Nat) : keys (n + 1) = keys n ++ [.int ((n + 1 : Nat) : Int)] := by
  simp [keys, List.range_succ]

theorem keys_add (n m : Nat) : keys (n + m) = keys n ++ (keys m).map (Val.shift n) := by
  simp only [keys, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp, Val.shift, Val.int.injEq]; omega

theorem shift_keys {n m : Nat} {v} (h : v ∈ keys m) : v.shift n ∉ keys n := by
  obtain ⟨i, -, rfl⟩ := mem_keys.1 h
  intro h'
  obtain ⟨i', hi', e⟩ := mem_keys.1 h'
  simp only [Val.shift, Val.int.injEq] at e; omega

/-- A tuple, as a function on `1..n` says. -/
theorem fits_tuple {j k κ} {G : Den (.fcn κ)} {l : List Val} (hd : G.IsSeq l.length)
    (hv : ∀ p ∈ (keys l.length).zip l, Fits χ w j k κ (G.2 p.1) p.2) : Fits χ w j k (.fcn κ) G (tuple l) := by
  rw [tuple_keys]
  refine ⟨fun v h => keys_atom ((hd v).1 h), .inl ⟨_, rfl, fun v u h => ⟨(hd v).2 (List.of_mem_zip h).1, hv _ h⟩,
    fun v h => mem_zip_left (by simp [keys]) ((hd v).1 h), ?_⟩⟩
  rw [List.map_fst_zip (by simp [keys])]; exact keys_nodup _

/-- A sequence's elements, of a function `force` gave on `1..n`. -/
theorem Fcn.seqArg_good {α : Type} {j k} {V V' : α → Val → Prop} {F P} {G : Val → α} (h : Fcn χ w j k V V' F P G)
    (hf : Forced F) {n} (hs : ∀ v, P v ↔ v ∈ Ref.keys n) :
    Good (Ctx.seqArg F) fun l => l.length = n ∧ ∀ p ∈ (Ref.keys n).zip l, V (G p.1) p.2 := by
  rcases h.2 with ⟨g, rfl, hg, hc, hgn⟩ | ⟨S, x, e, ρ, σ, rfl, -⟩
  · have hdom : ∀ v, v ∈ g.map Prod.fst ↔ v ∈ Ref.keys n := fun v => (h.keys v).trans (hs v)
    obtain ⟨l, hl⟩ := seq?_some hgn hdom
    have hn : l.length = n := keys_inj fun v => (seq?_keys hgn hl v).symm.trans (hdom v)
    simp only [Ctx.seqArg, hl]
    subst hn
    exact Good.pure ⟨rfl, fun p hp => (hg p.1 p.2 ((seq?_spec hl).2 p hp)).2⟩
  · simp only [Ctx.seqArg, Val.seq?]
    exact (h.notFinite (Φ := fun _ => False) hf fun g e => nomatch e).bind fun _ h => h.elim

theorem keys_one_add (n : Nat) : keys (n + 1) = .int 1 :: (keys n).map (Val.shift 1) := by
  rw [Nat.add_comm, keys_add]; rfl

theorem mem_zip_map_left {α β : Type} {f : α → α} {l : List α} {l' : List β} {a b} (h : (a, b) ∈ l.zip l') :
    (f a, b) ∈ (l.map f).zip l' := by
  rw [List.zip_map_left]; exact List.mem_map.2 ⟨_, h, rfl⟩

theorem keys_ne_succ {n v} (h : v ∈ keys n) : v ≠ .int ((n + 1 : Nat) : Int) := by
  obtain ⟨i, hi, rfl⟩ := mem_keys.1 h
  simp only [ne_eq, Val.int.injEq]; omega

theorem shift_back {n v} (h : v ∈ keys n) {a : Int} : (v.shift a).shift (-a) = v := by
  obtain ⟨i, -, rfl⟩ := mem_keys.1 h
  simp only [Val.shift, Val.int.injEq]; omega

variable (χ w) in
/-- A sequence's value, forced: as its denotation says, and as `force`
leaves it. -/
def SeqArg (j k : Nat) (κ : Kind) (x : D) (A : Val) : Prop :=
  ∃ g, x = ⟨.fcn κ, g⟩ ∧ Fits χ w j k (.fcn κ) g A ∧ Forced A

theorem FitsD.forceSeq {j k κ x A i} (hi : i ≤ k) (hij : i ≤ j) (h : FitsD χ w j k (.fcn κ) x A) :
    Good ((tie (.classical χ) w i).force A) (SeqArg χ w j k κ x) := by
  obtain ⟨g, rfl, hA⟩ := h
  have hA : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) A g.1 g.2 := hA
  exact (hA.force' hi hij).imp fun _ h => ⟨g, rfl, h.1, h.2⟩

theorem den_seq1 (δ : DEnv) (s : Expr) :
    den δ (.op "Len" [s]) = D.op1 δ "Len" (den δ s) ∧ den δ (.op "Head" [s]) = D.op1 δ "Head" (den δ s) ∧
      den δ (.op "Tail" [s]) = D.op1 δ "Tail" (den δ s) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [den] <;> exact fun h => absurd h (by decide)

theorem den_seq2 (δ : DEnv) (a b : Expr) :
    den δ (.op "Append" [a, b]) = D.op2 δ "Append" (den δ a) (den δ b) ∧
      den δ (.op "\\o" [a, b]) = D.op2 δ "\\o" (den δ a) (den δ b) := by
  refine ⟨?_, ?_⟩ <;> rw [den] <;> first | simp [D.intOps] | exact fun h => absurd h (by decide)

/-! ## The fragment -/

variable (χ w) in
/-- A binder's body, with the name bound to each member of the set it
ranges over, at each level and depth below: to each value as the member
says (`Below`, as a value's claims hold below). -/
def Bodies (j k : Nat) (ρ : Env) (δ : DEnv) (x : String) (κ : Kind) (S : Den (.set κ)) (κ' : Kind)
    (Fr : Nat → Nat → Env → DEnv → Kind → Prop) : Prop :=
  ∀ j' k', Below j' k' j k → ∀ y u, Den.mem κ S y → Fits χ w j' k' κ y u →
    Fr j' k' ((x, .val u) :: ρ) (δ.bind x ⟨κ, y⟩) κ'

variable (χ w) in
/-- The fragment, by kind (the module's docstring lists it): names
defined, `LET` and operators applied, of any kind; atoms; Booleans;
functions from atoms; and sets of any kind. -/
inductive Frag : Nat → Nat → Env → DEnv → Kind → Expr → Prop
  | int {j k ρ δ} n : Frag j k ρ δ .atom (.int n)
  | str {j k ρ δ} s : Frag j k ρ δ .atom (.str s)
  | bool {j k ρ δ} b : Frag j k ρ δ .atom (.bool b)
  | val {j k ρ δ x V κ} : ρ.lookup x = some (.val V) → FitsD χ w j k κ (δ.val x) V → Frag j k ρ δ κ (.name x)
  | defn {j k ρ δ x d ρ' δ' κ} : (ρ.lookup x <|> w.defs.lookup x) = some (.expr d ρ') →
      Frag j k ρ' δ' κ d → δ.val x = den δ' d → Frag j k ρ δ κ (.name x)
  | letIn {j k ρ δ x d body κ} : Frag j k ((x, .expr d ρ) :: ρ) (δ.bind x (den δ d)) κ body →
      Frag j k ρ δ κ (.letIn x [] d body)
  | call {j k ρ δ o args ps body ρ' δ' κ} : (ρ.lookup o <|> w.defs.lookup o) = some (.op ps body ρ') →
      ps.length = args.length →
      Frag j k (ps.zip (args.map (argDef w ρ)) ++ ρ') δ' κ body → den δ (.op o args) = den δ' body →
      Frag j k ρ δ κ (.op o args)
  | letOp {j k ρ δ f ps d body κ} : ps ≠ [] →
      Frag j k ((f, .op ps d ρ) :: ρ) (δ.bindOp f fun ds => den (δ.binds (ps.zip ds)) d) κ body →
      Frag j k ρ δ κ (.letIn f ps d body)
  | lit {j k ρ δ ts κ} : Builtin w ρ "{}" → δ.kind (.op "{}" ts) = .set κ → (∀ t ∈ ts, Frag j k ρ δ κ t) →
      Frag j k ρ δ (.set κ) (.op "{}" ts)
  | cup {j k ρ δ a b κ} : Builtin w ρ "\\cup" → Frag j k ρ δ (.set κ) a → Frag j k ρ δ (.set κ) b →
      Frag j k ρ δ (.set κ) (.op "\\cup" [a, b])
  | cap {j k ρ δ a b κ} : Builtin w ρ "\\cap" → Frag j k ρ δ (.set κ) a → Frag j k ρ δ (.set κ) b →
      Frag j k ρ δ (.set κ) (.op "\\cap" [a, b])
  | diff {j k ρ δ a b κ} : Builtin w ρ "\\" → Frag j k ρ δ (.set κ) a → Frag j k ρ δ (.set κ) b →
      Frag j k ρ δ (.set κ) (.op "\\" [a, b])
  | filter {j k ρ δ x s p κ} : Frag j k ρ δ (.set κ) s →
      Bodies χ w j k ρ δ x κ ((den δ s).get (.set κ)) .bool (Frag · · · · · p) →
      Frag j k ρ δ (.set κ) (.bind .filter x s p)
  | map {j k ρ δ x s e κ κ'} : Frag j k ρ δ (.set κ) s → δ.kind (.bind .map x s e) = .set κ' →
      Bodies χ w j k ρ δ x κ ((den δ s).get (.set κ)) κ' (Frag · · · · · e) →
      Frag j k ρ δ (.set κ') (.bind .map x s e)
  | all {j k ρ δ x s p κ} : Frag j k ρ δ (.set κ) s →
      Bodies χ w j k ρ δ x κ ((den δ s).get (.set κ)) .bool (Frag · · · · · p) →
      Frag j k ρ δ .bool (.bind .all x s p)
  | ex {j k ρ δ x s p κ} : Frag j k ρ δ (.set κ) s →
      Bodies χ w j k ρ δ x κ ((den δ s).get (.set κ)) .bool (Frag · · · · · p) →
      Frag j k ρ δ .bool (.bind .ex x s p)
  | choose {j k ρ δ x s p κ} : Chooses χ → δ.choose = χ → Frag j k ρ δ (.set κ) s →
      Bodies χ w j k ρ δ x κ ((den δ s).get (.set κ)) .bool (Frag · · · · · p) →
      (∃ y, Den.mem κ ((den δ s).get (.set κ)) y ∧ (den (δ.bind x ⟨κ, y⟩) p).holds) →
      (∀ y, Den.mem κ ((den δ s).get (.set κ)) y → ∃ v, Den.Rep κ v y) →
      Frag j k ρ δ κ (.bind .choose x s p)
  | eq {j k ρ δ a b κ} : Builtin w ρ "=" → Frag j k ρ δ κ a → Frag j k ρ δ κ b → Frag j k ρ δ .bool (.op "=" [a, b])
  | mem {j k ρ δ a b κ} : Builtin w ρ "\\in" → Frag j k ρ δ κ a → Frag j k ρ δ (.set κ) b →
      Frag j k ρ δ .bool (.op "\\in" [a, b])
  | sub {j k ρ δ a b κ} : Builtin w ρ "\\subseteq" → Frag j k ρ δ (.set κ) a → Frag j k ρ δ (.set κ) b →
      Frag j k ρ δ .bool (.op "\\subseteq" [a, b])
  | and {j k ρ δ p q} : Builtin w ρ "/\\" → Frag j k ρ δ .bool p → Frag j k ρ δ .bool q →
      Frag j k ρ δ .bool (.op "/\\" [p, q])
  | or {j k ρ δ p q} : Builtin w ρ "\\/" → Frag j k ρ δ .bool p → Frag j k ρ δ .bool q →
      Frag j k ρ δ .bool (.op "\\/" [p, q])
  | not {j k ρ δ p} : Builtin w ρ "~" → Frag j k ρ δ .bool p → Frag j k ρ δ .bool (.op "~" [p])
  | imp {j k ρ δ p q} : Builtin w ρ "=>" → Frag j k ρ δ .bool p → Frag j k ρ δ .bool q →
      Frag j k ρ δ .bool (.op "=>" [p, q])
  | iff {j k ρ δ p q} : Builtin w ρ "<=>" → Frag j k ρ δ .bool p → Frag j k ρ δ .bool q →
      Frag j k ρ δ .bool (.op "<=>" [p, q])
  | neq {j k ρ δ a b κ} : Builtin w ρ "#" → Frag j k ρ δ κ a → Frag j k ρ δ κ b → Frag j k ρ δ .bool (.op "#" [a, b])
  | notin {j k ρ δ a b κ} : Builtin w ρ "\\notin" → Frag j k ρ δ κ a → Frag j k ρ δ (.set κ) b →
      Frag j k ρ δ .bool (.op "\\notin" [a, b])
  | len {j k ρ δ s κ} : Builtin w ρ "Len" → Frag j k ρ δ (.fcn κ) s →
      (∃ n, ((den δ s).get (.fcn κ)).IsSeq n) → Frag j k ρ δ .atom (.op "Len" [s])
  | head {j k ρ δ s κ} : Builtin w ρ "Head" → Frag j k ρ δ (.fcn κ) s →
      (∃ n, ((den δ s).get (.fcn κ)).IsSeq (n + 1)) → Frag j k ρ δ κ (.op "Head" [s])
  | tail {j k ρ δ s κ} : Builtin w ρ "Tail" → Frag j k ρ δ (.fcn κ) s →
      (∃ n, ((den δ s).get (.fcn κ)).IsSeq (n + 1)) → Frag j k ρ δ (.fcn κ) (.op "Tail" [s])
  | append {j k ρ δ s e κ} : Builtin w ρ "Append" → Frag j k ρ δ (.fcn κ) s → Frag j k ρ δ κ e →
      (∃ n, ((den δ s).get (.fcn κ)).IsSeq n) → Frag j k ρ δ (.fcn κ) (.op "Append" [s, e])
  | concat {j k ρ δ s t κ} : Builtin w ρ "\\o" → Frag j k ρ δ (.fcn κ) s → Frag j k ρ δ (.fcn κ) t →
      (∃ n, ((den δ s).get (.fcn κ)).IsSeq n) → (∃ m, ((den δ t).get (.fcn κ)).IsSeq m) →
      Frag j k ρ δ (.fcn κ) (.op "\\o" [s, t])
  | memSeq {j k ρ δ f s κ} : Builtin w ρ "\\in" → Builtin w ρ "Seq" → Frag j k ρ δ (.fcn κ) f →
      Frag j k ρ δ (.set κ) s → Frag j k ρ δ .bool (.op "\\in" [f, .op "Seq" [s]])
  | memProduct {j k ρ δ f ts κ} : Builtin w ρ "\\in" → Builtin w ρ "\\X" →
      δ.kind (.op "\\X" ts) = .set (.fcn κ) → Frag j k ρ δ (.fcn κ) f →
      (∀ t ∈ ts, Frag j k ρ δ (.set κ) t) → Frag j k ρ δ .bool (.op "\\in" [f, .op "\\X" ts])
  | memRecordSet {j k ρ δ f fields κ} : Builtin w ρ "\\in" → (fields.map Prod.fst).Nodup →
      δ.kind (.recordSet fields) = .set (.fcn κ) → Frag j k ρ δ (.fcn κ) f →
      (∀ p ∈ fields, Frag j k ρ δ (.set κ) p.2) → Frag j k ρ δ .bool (.op "\\in" [f, .recordSet fields])
  | memFunSet {j k ρ δ f s t κ} : Builtin w ρ "\\in" → Builtin w ρ "->" → Frag j k ρ δ (.fcn κ) f →
      Frag j k ρ δ (.set .atom) s → Frag j k ρ δ (.set κ) t → Frag j k ρ δ .bool (.op "\\in" [f, .op "->" [s, t]])
  | memSubset {j k ρ δ a s κ} : Builtin w ρ "\\in" → Builtin w ρ "SUBSET" → Frag j k ρ δ (.set κ) a →
      Frag j k ρ δ (.set κ) s → Frag j k ρ δ .bool (.op "\\in" [a, .op "SUBSET" [s]])
  | union {j k ρ δ s κ} : Builtin w ρ "UNION" → Frag j k ρ δ (.set (.set κ)) s →
      Frag j k ρ δ (.set κ) (.op "UNION" [s])
  | card {j k ρ δ s κ} : Builtin w ρ "Cardinality" → Frag j k ρ δ (.set κ) s →
      (∃ n, Den.Count κ ((den δ s).get (.set κ)) n) → Frag j k ρ δ .atom (.op "Cardinality" [s])
  | case {j k ρ δ arms o κ} : (∀ pa ∈ arms, Frag j k ρ δ .bool pa.1) →
      (∀ pa ∈ arms, (den δ pa.1).holds → Frag j k ρ δ κ pa.2) →
      (∀ e, o = some e → (∀ pa ∈ arms, ¬ (den δ pa.1).holds) → Frag j k ρ δ κ e) →
      (o = none → ∃ pa ∈ arms, (den δ pa.1).holds) →
      (∀ pa ∈ arms, ∀ pb ∈ arms, (den δ pa.1).holds → (den δ pb.1).holds →
        Den.eqv κ ((den δ pa.2).get κ) ((den δ pb.2).get κ)) →
      Frag j k ρ δ κ (.case arms o)
  | fcn {j k ρ δ x s e κ} : Frag j k ρ δ (.set .atom) s → δ.kind (.bind .fcn x s e) = .fcn κ →
      (∀ v, (den δ s).get (.set .atom) v → ∀ ρ', (∀ y, y ≠ "$self" → ρ'.lookup y = ((x, .val v) :: ρ).lookup y) →
        Frag j k ρ' (δ.bind x ⟨.atom, v⟩) κ e) →
      Frag j k ρ δ (.fcn κ) (.bind .fcn x s e)
  | app {j k ρ δ f a κ} : Builtin w ρ "app" → Frag j k ρ δ (.fcn κ) f → Frag j k ρ δ .atom a →
      (∃ u, den δ a = ⟨.atom, u⟩ ∧ ((den δ f).get (.fcn κ)).1 u) → Frag j k ρ δ κ (.op "app" [f, a])
  | domain {j k ρ δ f κ} : Builtin w ρ "DOMAIN" → Frag j k ρ δ (.fcn κ) f →
      Frag j k ρ δ (.set .atom) (.op "DOMAIN" [f])
  | tuple {j k ρ δ ts κ} : Builtin w ρ "<<>>" → δ.kind (.op "<<>>" ts) = .fcn κ → (∀ t ∈ ts, Frag j k ρ δ κ t) →
      Frag j k ρ δ (.fcn κ) (.op "<<>>" ts)
  | record {j k ρ δ fields κ} : (fields.map Prod.fst).Nodup → δ.kind (.record fields) = .fcn κ →
      (∀ p ∈ fields, Frag j k ρ δ κ p.2) → Frag j k ρ δ (.fcn κ) (.record fields)
  | ite {j k ρ δ p a b κ} : Builtin w ρ "IF" → Frag j k ρ δ .bool p →
      ((den δ p).holds → Frag j k ρ δ κ a) → (¬ (den δ p).holds → Frag j k ρ δ κ b) →
      Frag j k ρ δ κ (.op "IF" [p, a, b])
  | recfcn {j k ρ δ x s e κ} : Frag j k ρ δ (.set .atom) s →
      (κ.plain ∨ ∃ κ', κ = .fcn κ' ∧ κ'.plain ∧ ∀ v F, Table w ((x, .val v) :: ("$self", .val F) :: ρ) e) →
      δ.kind (.bind .recfcn x s e) = .fcn κ →
      (∃ G : Val → Den κ, ∀ v, (den δ s).get (.set .atom) v →
        G v = (den ((δ.bind "$self" ⟨.fcn κ, ((den δ s).get (.set .atom), G)⟩).bind x ⟨.atom, v⟩) e).get κ) →
      (∀ j' k', Below j' k' j k → ∀ F v, FitsD χ w j' k' (.fcn κ) (den δ (.bind .recfcn x s e)) F →
        (den δ s).get (.set .atom) v →
        Frag j' k' ((x, .val v) :: ("$self", .val F) :: ρ)
          ((δ.bind "$self" (den δ (.bind .recfcn x s e))).bind x ⟨.atom, v⟩) κ e) →
      Frag j k ρ δ (.fcn κ) (.bind .recfcn x s e)
  | except {j k ρ δ f us κ} : Frag j k ρ δ (.fcn κ) f → (∀ u ∈ us, ∀ t ∈ u.1, Frag j k ρ δ .atom t) →
      (∀ u ∈ us, (Kind.fcn κ).deep u.1.length) →
      (∀ u ∈ us, ∀ j' k', Below j' k' j k → ∀ v d, Fits χ w j' k' ((Kind.fcn κ).at u.1.length) d v →
        Frag j' k' (("@", .val v) :: ρ) (δ.bind "@" ⟨_, d⟩) ((Kind.fcn κ).at u.1.length) u.2) →
      Frag j k ρ δ (.fcn κ) (.except f us)
  | arith {j k ρ δ o a b} : Builtin w ρ o → o ∈ ["+", "-", "*", "\\div", "%", "^"] →
      Frag j k ρ δ .atom a → Frag j k ρ δ .atom b → (∃ v, den δ (.op o [a, b]) = ⟨.atom, v⟩) →
      Frag j k ρ δ .atom (.op o [a, b])
  | neg {j k ρ δ a} : Builtin w ρ "-." → Frag j k ρ δ .atom a → (∃ v, den δ (.op "-." [a]) = ⟨.atom, v⟩) →
      Frag j k ρ δ .atom (.op "-." [a])
  | less {j k ρ δ o a b} : Builtin w ρ o → o ∈ ["<", "<=", ">", ">="] → Frag j k ρ δ .atom a → Frag j k ρ δ .atom b →
      (∃ m, den δ a = ⟨.atom, .int m⟩) → (∃ n, den δ b = ⟨.atom, .int n⟩) → Frag j k ρ δ .bool (.op o [a, b])
  | range {j k ρ δ a b} : Builtin w ρ ".." → Frag j k ρ δ .atom a → Frag j k ρ δ .atom b →
      (∃ m, den δ a = ⟨.atom, .int m⟩) → (∃ n, den δ b = ⟨.atom, .int n⟩) → Frag j k ρ δ (.set .atom) (.op ".." [a, b])

theorem Bodies.mono {j k j' k' ρ δ x κ S κ'} {Fr : Nat → Nat → Env → DEnv → Kind → Prop}
    (h : Bodies χ w j k ρ δ x κ S κ' Fr) (hb : Below j' k' j k) : Bodies χ w j' k' ρ δ x κ S κ' Fr :=
  fun j'' k'' hb' => h j'' k'' (hb'.trans hb)

/-- The fragment at a lower level and depth. -/
theorem Frag.mono {j k ρ δ κ e} (h : Frag χ w j k ρ δ κ e) : ∀ {j' k'}, Below j' k' j k → Frag χ w j' k' ρ δ κ e := by
  induction h with
  | int n => exact fun _ => .int n
  | str n => exact fun _ => .str n
  | bool n => exact fun _ => .bool n
  | val hx hV => exact fun hb => .val hx (hV.mono hb)
  | defn hx _ hd ih => exact fun hb => .defn hx (ih hb) hd
  | letIn _ ih => exact fun hb => .letIn (ih hb)
  | call hx hn _ hd ih => exact fun hb => .call hx hn (ih hb) hd
  | letOp hp _ ih => exact fun hb => .letOp hp (ih hb)
  | lit hl hk _ ih => exact fun hb => .lit hl hk fun t ht => ih t ht hb
  | cup hl _ _ iha ihb => exact fun hb => .cup hl (iha hb) (ihb hb)
  | cap hl _ _ iha ihb => exact fun hb => .cap hl (iha hb) (ihb hb)
  | diff hl _ _ iha ihb => exact fun hb => .diff hl (iha hb) (ihb hb)
  | filter _ hp ihs _ => exact fun hb => .filter (ihs hb) (hp.mono hb)
  | map _ hk he ihs _ => exact fun hb => .map (ihs hb) hk (he.mono hb)
  | all _ hp ihs _ => exact fun hb => .all (ihs hb) (hp.mono hb)
  | ex _ hp ihs _ => exact fun hb => .ex (ihs hb) (hp.mono hb)
  | choose hχ hδ _ hp hex hrep ihs _ => exact fun hb => .choose hχ hδ (ihs hb) (hp.mono hb) hex hrep
  | eq hl _ _ iha ihb => exact fun hb => .eq hl (iha hb) (ihb hb)
  | mem hl _ _ iha ihb => exact fun hb => .mem hl (iha hb) (ihb hb)
  | sub hl _ _ iha ihb => exact fun hb => .sub hl (iha hb) (ihb hb)
  | and hl _ _ iha ihb => exact fun hb => .and hl (iha hb) (ihb hb)
  | or hl _ _ iha ihb => exact fun hb => .or hl (iha hb) (ihb hb)
  | not hl _ ih => exact fun hb => .not hl (ih hb)
  | imp hl _ _ iha ihb => exact fun hb => .imp hl (iha hb) (ihb hb)
  | iff hl _ _ iha ihb => exact fun hb => .iff hl (iha hb) (ihb hb)
  | neq hl _ _ iha ihb => exact fun hb => .neq hl (iha hb) (ihb hb)
  | notin hl _ _ iha ihb => exact fun hb => .notin hl (iha hb) (ihb hb)
  | len hl _ hn ih => exact fun hb => .len hl (ih hb) hn
  | head hl _ hn ih => exact fun hb => .head hl (ih hb) hn
  | tail hl _ hn ih => exact fun hb => .tail hl (ih hb) hn
  | append hl _ _ hn ihs ihe => exact fun hb => .append hl (ihs hb) (ihe hb) hn
  | concat hl _ _ hn hm ihs iht => exact fun hb => .concat hl (ihs hb) (iht hb) hn hm
  | memSeq hl hs _ _ ihf ihs => exact fun hb => .memSeq hl hs (ihf hb) (ihs hb)
  | memProduct hl hx hk _ _ ihf ih => exact fun hb => .memProduct hl hx hk (ihf hb) fun t ht => ih t ht hb
  | memRecordSet hl hn hk _ _ ihf ih => exact fun hb => .memRecordSet hl hn hk (ihf hb) fun p hp => ih p hp hb
  | memFunSet hl hs _ _ _ ihf ihs iht => exact fun hb => .memFunSet hl hs (ihf hb) (ihs hb) (iht hb)
  | memSubset hl hs _ _ iha ihs => exact fun hb => .memSubset hl hs (iha hb) (ihs hb)
  | union hl _ ih => exact fun hb => .union hl (ih hb)
  | card hl _ hn ih => exact fun hb => .card hl (ih hb) hn
  | case _ _ _ hn he ihg iha iho =>
    exact fun hb => .case (fun pa h => ihg pa h hb) (fun pa h hp => iha pa h hp hb) (fun e h hn => iho e h hn hb) hn he
  | fcn _ hk _ ihs ihe => exact fun hb => .fcn (ihs hb) hk fun v hv ρ' hρ => ihe v hv ρ' hρ hb
  | app hl _ _ hd ihf iha => exact fun hb => .app hl (ihf hb) (iha hb) hd
  | domain hl _ ih => exact fun hb => .domain hl (ih hb)
  | tuple hl hk _ ih => exact fun hb => .tuple hl hk fun t ht => ih t ht hb
  | record hn hk _ ih => exact fun hb => .record hn hk fun p hp => ih p hp hb
  | ite hl _ _ _ ihp iha ihb => exact fun hb => .ite hl (ihp hb) (fun h => iha h hb) fun h => ihb h hb
  | recfcn _ hκ hk hG he ihs _ => exact fun hb => .recfcn (ihs hb) hκ hk hG fun j' k' hb' => he j' k' (hb'.trans hb)
  | except _ _ hd he ihf ihk _ =>
    exact fun hb => .except (ihf hb) (fun u hu t ht => ihk u hu t ht hb) hd
      fun u hu j' k' hb' => he u hu j' k' (hb'.trans hb)
  | arith hl ho _ _ hv iha ihb => exact fun hb => .arith hl ho (iha hb) (ihb hb) hv
  | neg hl _ hv ih => exact fun hb => .neg hl (ih hb) hv
  | less hl ho _ _ ha hb' iha ihb => exact fun hb => .less hl ho (iha hb) (ihb hb) ha hb'
  | range hl _ _ ha hb' iha ihb => exact fun hb => .range hl (iha hb) (ihb hb) ha hb'

variable (χ w) in
/-- A value of an expression of the fragment, as its denotation says. -/
def Holds (j k : Nat) (δ : DEnv) (κ : Kind) (e : Expr) (R : Val) : Prop := FitsD χ w j k κ (den δ e) R

theorem Holds.congr {j k δ δ' κ e e' R} (h : den δ e = den δ' e') :
    Holds χ w j k δ κ e R ↔ Holds χ w j k δ' κ e' R := by
  simp only [Holds, h]

theorem Holds.canon {j k δ κ e R} (h : Holds χ w j k δ κ e R) : Holds χ w j k δ κ e R.canon := FitsD.canon h

/-- An evaluation one level down, as the evaluator's at each depth. -/
theorem sem_good {j k ρ δ κ e}
    (h : ∀ n < k, ∀ σ, Good ((tie (.classical χ) w n).eval σ ρ e) (Holds χ w j k δ κ e)) :
    ∀ n ≤ k, ∀ σ, Good (sem (.classical χ) w n σ ρ e) (Holds χ w j k δ κ e)
  | 0, _, _ => Good.unknown
  | n + 1, hn, σ => (h n hn σ).map fun _ hR => hR.canon

end

section
variable {χ : (Val → Prop) → Val} {w : World}

theorem mapM_pure {f : Val → M Val} : ∀ {vs : List Val}, (∀ v ∈ vs, f v = pure v) → vs.mapM f = pure vs
  | [], _ => rfl
  | v :: vs, h => by
    rw [List.mapM_cons, h v (.head _), mapM_pure fun u hu => h u (.tail _ hu)]; rfl

/-- `force` of each of a list of values, each kept as it is related. -/
theorem mapM_force {f : Val → M Val} {Φ : Expr → Val → Prop} (hf : ∀ a A, Φ a A → Good (f A) (Φ a)) :
    ∀ {args : List Expr} {vs : List Val}, Zip Φ args vs → Good (vs.mapM f) (Zip Φ args)
  | [], [], _ => Good.pure ⟨rfl, fun _ h => nomatch h⟩
  | a :: args, A :: vs, ⟨hl, hz⟩ => by
    rw [List.mapM_cons]
    refine (hf a A (hz (a, A) (.head _))).bind fun B hB =>
      (mapM_force hf ⟨by simpa using hl, fun p hp => hz p (.tail _ hp)⟩).bind fun bs hbs => ?_
    exact Good.pure ⟨by simp [hbs.1], fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hB
      · exact hbs.2 p hp⟩
  | [], _ :: _, ⟨hl, _⟩ | _ :: _, [], ⟨hl, _⟩ => by simp at hl

/-- The arguments of a built-in operator, evaluated one by one, then its
values. -/
theorem predicate_good {o} {r : M Val} {Ψ : Val → Prop} (h : Good r Ψ) : Good (predicate o r) Ψ := by
  unfold predicate; split
  · exact boolean_good h
  · exact h

theorem strictOp_good {σ ρ o args n} (hap : o ≠ "app") {Φ : Expr → Val → Prop} {Ψ : Val → Prop}
    (ha : ∀ a ∈ args, Good (sem (.classical χ) w n σ ρ a) (Φ a))
    (hp : ∀ a A, Φ a A → Good ((tie (.classical χ) w n).force A) (Φ a))
    (hs : ∀ vs, Zip Φ args vs → Good ((tie (.classical χ) w n).strict o vs) Ψ)
    (hk : Ctx.strictOps.contains o = true := by decide) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o args) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  simp only [this, hk, Bool.not_true, Bool.false_eq_true, ite_false]
  refine predicate_good ?_
  exact (mapM_good fun a h => operand_good (ha a h)).bind fun vs hz => (mapM_force hp hz).bind hs

/-- `strictOp` of two arguments, each as `force` leaves it. -/
theorem strictOp2_good' {σ ρ o a b n} (hap : o ≠ "app") {Φa Φb Φa' Φb' Ψ : Val → Prop}
    (ha : Good (sem (.classical χ) w n σ ρ a) Φa) (hb : Good (sem (.classical χ) w n σ ρ b) Φb)
    (pa : ∀ A, Φa A → Good ((tie (.classical χ) w n).force A) Φa')
    (pb : ∀ B, Φb B → Good ((tie (.classical χ) w n).force B) Φb')
    (hs : ∀ A B, Φa' A → Φb' B → Good ((tie (.classical χ) w n).strict o [A, B]) Ψ)
    (hk : Ctx.strictOps.contains o = true := by decide) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o [a, b]) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  have two : ∀ {f : Expr → M Val}, [a, b].mapM f = (do let A ← f a; let B ← f b; pure [A, B]) := by
    intro f; simp [List.mapM_cons]
  simp only [this, two, bind_assoc, hk, Bool.not_true, Bool.false_eq_true, ite_false]
  refine predicate_good ?_
  refine (operand_good ha).bind fun A hA => (operand_good hb).bind fun B hB => ?_
  simp only [pure_bind, List.mapM_cons, List.mapM_nil, bind_assoc]
  exact (pa A hA).bind fun A' hA' => (pb B hB).bind fun B' hB' => hs A' B' hA' hB'

theorem strictOp2_good {σ ρ o a b n} (hap : o ≠ "app") {Φa Φb Ψ : Val → Prop}
    (ha : Good (sem (.classical χ) w n σ ρ a) Φa) (hb : Good (sem (.classical χ) w n σ ρ b) Φb)
    (pa : ∀ A, Φa A → Good ((tie (.classical χ) w n).force A) Φa)
    (pb : ∀ B, Φb B → Good ((tie (.classical χ) w n).force B) Φb)
    (hs : ∀ A B, Φa A → Φb B → Good ((tie (.classical χ) w n).strict o [A, B]) Ψ)
    (hk : Ctx.strictOps.contains o = true := by decide) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o [a, b]) Ψ :=
  strictOp2_good' hap ha hb pa pb hs hk

/-- `strictOp` of one argument, as `force` leaves it. -/
theorem strictOp1_good' {σ ρ o a n} (hap : o ≠ "app") {Φ Φ' Ψ : Val → Prop}
    (ha : Good (sem (.classical χ) w n σ ρ a) Φ) (pa : ∀ A, Φ A → Good ((tie (.classical χ) w n).force A) Φ')
    (hs : ∀ A, Φ' A → Good ((tie (.classical χ) w n).strict o [A]) Ψ)
    (hk : Ctx.strictOps.contains o = true := by decide) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o [a]) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  have one : ∀ {f : Expr → M Val}, [a].mapM f = (do let A ← f a; pure [A]) := by
    intro f; simp [List.mapM_cons]
  simp only [this, one, bind_assoc, hk, Bool.not_true, Bool.false_eq_true, ite_false]
  refine predicate_good ?_
  refine (operand_good ha).bind fun A hA => ?_
  simp only [pure_bind, List.mapM_cons, List.mapM_nil, bind_assoc]
  exact (pa A hA).bind fun A' hA' => hs A' hA'

theorem strictOp1_good {σ ρ o a n} (hap : o ≠ "app") {Φ Ψ : Val → Prop}
    (ha : Good (sem (.classical χ) w n σ ρ a) Φ) (pa : ∀ A, Φ A → Good ((tie (.classical χ) w n).force A) Φ)
    (hs : ∀ A, Φ A → Good ((tie (.classical χ) w n).strict o [A]) Ψ)
    (hk : Ctx.strictOps.contains o = true := by decide) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o [a]) Ψ :=
  strictOp1_good' hap ha pa hs hk

theorem strict_two (c : Ctx) {o A B} (h1 : o ≠ "{}") (h2 : o ≠ "<<>>") (h3 : o ≠ "\\X") :
    c.strict o [A, B] = c.strict2 o A B := by
  unfold Ctx.strict; split <;> simp_all

theorem strict2_arith (c : Ctx) {o f} (ho : o ∈ D.intOps)
    (hf : Ctx.arith o = some f) (m n : Int) : c.strict2 o (.int m) (.int n) = f m n := by
  simp only [D.intOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Ctx.arith, Option.some.injEq] at hf; subst hf; rfl

theorem strict_one (c : Ctx) {o A} (h1 : o ≠ "{}") (h2 : o ≠ "<<>>") (h3 : o ≠ "\\X") :
    c.strict o [A] = c.strict1 o A := by
  unfold Ctx.strict; split <;> simp_all

theorem op_call (c : Ctx) {σ ρ o args ps body ρ'} (hl : c.lookup ρ o = some (.op ps body ρ')) :
    c.op σ ρ o args = if ps.length != args.length then undef s!"{o} applied to {args.length} arguments"
      else c.ev σ (ps.zip (args.map (c.arg ρ)) ++ ρ') body := by
  unfold Ctx.op; rw [hl]

theorem op_if (c : Ctx) {σ ρ p a b} (hl : c.lookup ρ "IF" = none) :
    c.op σ ρ "IF" [p, a, b] = (do c.ev σ ρ (if ← guard (c.ev σ ρ p) then a else b)) := by
  unfold Ctx.op; rw [hl]; simp

/-- `a = b` and `a # b` past `e = e`: as the operator of their values, or unknown. -/
def eqOp (c : Ctx) (σ : St) (ρ : Env) (o : String) (a b : Expr) : M Val :=
  predicate o <| bothOpen (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ b)) fun x y => do
    c.strict o (← [x, y].mapM c.force)

theorem op_eq_same (c : Ctx) {σ ρ a b} (hl : c.lookup ρ "=" = none) :
    c.op σ ρ "=" [a, b] = if a.same b then pure (.bool true) else eqOp c σ ρ "=" a b := by
  unfold Ctx.op; rw [hl]; simp [eqOp]

theorem op_neq_same (c : Ctx) {σ ρ a b} (hl : c.lookup ρ "#" = none) :
    c.op σ ρ "#" [a, b] = if a.same b then pure (.bool false) else eqOp c σ ρ "#" a b := by
  unfold Ctx.op; rw [hl]; simp [eqOp]

/-- Where the operator of `a`'s and `b`'s values answers well, so does `eqOp`. -/
theorem eqOp_good {c : Ctx} {σ ρ o a b} {Φ : Val → Prop} (hk : Ctx.strictOps.contains o = true) (hap : o ≠ "app")
    (h : Good (Ctx.op.strictOp c σ ρ o [a, b]) Φ) : Good (eqOp c σ ρ o a b) Φ := by
  unfold Ctx.op.strictOp at h
  have hap' : (o == "app") = false := by simpa using hap
  simp only [hk, Bool.not_true, Bool.false_eq_true, ite_false, hap', List.mapM_cons, List.mapM_nil, bind_assoc,
    pure_bind] at h
  unfold eqOp
  rcases bothOpen_eq (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ b))
    (fun x y => do c.strict o (← [x, y].mapM c.force)) with e | ⟨why, e⟩ <;> rw [e]
  · simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]; exact h
  · intro hkn; exact absurd (by unfold predicate; split <;> rfl) (hkn why)


/-! ## Sets of any kind -/

/-- `A \cup B` of two sets of a kind. -/
theorem Fits.cup_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ S T A B} (hA : Fits χ w j k (.set κ) S A)
    (hB : Fits χ w j k (.set κ) T B) : Good ((tie (.classical χ) w n).strict2 "\\cup" A B)
      (Fits χ w j k (.set κ) fun y => Den.mem κ S y ∨ Den.mem κ T y) := by
  by_cases hκ : κ = .atom
  · subst hκ; exact strict2_cup n hA hB
  obtain ⟨x, rfl⟩ := hA.cases_set.resolve_right fun h => hκ h.1
  obtain ⟨y, rfl⟩ := hB.cases_set.resolve_right fun h => hκ h.1
  exact fits_mkSet n hn hk ((Fits.elems hA).append (Fits.elems hB))

/-- `A \cap B` of two sets of a kind. -/
theorem Fits.cap_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ S T A B} (hA : Fits χ w j k (.set κ) S A)
    (hB : Fits χ w j k (.set κ) T B) : Good ((tie (.classical χ) w n).strict2 "\\cap" A B)
      (Fits χ w j k (.set κ) fun y => Den.mem κ S y ∧ Den.mem κ T y) := by
  by_cases hκ : κ = .atom
  · subst hκ; exact strict2_cap n (by omega) hA hB
  obtain ⟨x, rfl⟩ := hA.cases_set.resolve_right fun h => hκ h.1
  obtain ⟨y, rfl⟩ := hB.cases_set.resolve_right fun h => hκ h.1
  exact (elems_filter n (Fits.eq_good n (by omega) (by omega)) (fun h e => Fits.congr (Den.eqv_symm e) h)
    (Fits.elems hA) (R := Den.mem κ T) fun u d hd _ => Fits.mem_good n hn (by omega) hd hB).imp
      fun _ ⟨z, e, hz⟩ => e ▸ Fits.of_elems' hz

/-- `A \ B` of two sets of a kind. -/
theorem Fits.diff_good (n) (hn : n ≤ k) (hk : k ≤ j) {κ S T A B} (hA : Fits χ w j k (.set κ) S A)
    (hB : Fits χ w j k (.set κ) T B) : Good ((tie (.classical χ) w n).strict2 "\\" A B)
      (Fits χ w j k (.set κ) fun y => Den.mem κ S y ∧ ¬ Den.mem κ T y) := by
  by_cases hκ : κ = .atom
  · subst hκ; exact strict2_diff n (by omega) hA hB
  obtain ⟨x, rfl⟩ := hA.cases_set.resolve_right fun h => hκ h.1
  obtain ⟨y, rfl⟩ := hB.cases_set.resolve_right fun h => hκ h.1
  simp only [Ctx.strict2, Val.isSet, Bool.not_true, Bool.false_eq_true, ite_false]
  exact (elems_filter n (Fits.eq_good n (by omega) (by omega)) (fun h e => Fits.congr (Den.eqv_symm e) h)
    (Fits.elems hA) (R := fun d => ¬ Den.mem κ T d) fun u d hd _ =>
      (Fits.mem_good n hn (by omega) hd hB).map fun c hc => by cases c <;> simp_all).imp
      fun _ ⟨z, e, hz⟩ => e ▸ Fits.of_elems' hz

/-- `[F EXCEPT !ks = e]` down a path of atoms, at a depth up to `k₀`,
where it answers: the update `den` gives. -/
theorem update_good {j₀ k₀ n σ ρ e} (hn : n ≤ k₀) {Fe : D → D} {κ'} :
    ∀ {ks : List Val} {κ} {d : Den κ} {F}, (∀ k ∈ ks, k.atom) → κ.deep ks.length → κ.at ks.length = κ' →
    (∀ v (d' : Den κ'), Fits χ w j₀ k₀ κ' d' v →
      Good ((tie (.classical χ) w n).ev σ (("@", .val v) :: ρ) e) (FitsD χ w j₀ k₀ κ' (Fe ⟨κ', d'⟩))) →
    Fits χ w j₀ k₀ κ d F →
    Good ((tie (.classical χ) w n).update σ ρ F ks e)
      (FitsD χ w j₀ k₀ κ ((D.mk κ d).update (ks.map (D.mk .atom)) Fe))
  | [], κ, d, F, _, _, hκ', he, hF => by
    rw [List.length_nil, Kind.at_zero] at hκ'
    subst hκ'
    simp only [Ctx.update, List.map_nil, D.update]
    exact (soft_good (he F d hF)).imp fun R hR => ⟨_, rfl, hR.get⟩
  | K :: ks, .fcn κ, f, F, ha, hd, hκ', he, hF => by
    have hF : Fcn χ w j₀ k₀ (Fits χ w j₀ k₀ κ) (Fits χ w (j₀ - 1) (j₀ - 1) κ) F f.1 f.2 := hF
    rcases hF.2 with ⟨g, rfl, hg, hc, hgn⟩ | ⟨S, x, b, ρ0, σ0, rfl, hS, -⟩
    · simp only [Ctx.update, List.map_cons]
      refine (mapM_good (Φ := fun p q => q.1 = p.1 ∧
          (p.1 = K → FitsD χ w j₀ k₀ κ ((D.mk κ (f.2 p.1)).update (ks.map (D.mk .atom)) Fe) q.2) ∧
          (p.1 ≠ K → q.2 = p.2)) fun p hp => ?_).map fun g' hz => ⟨_, rfl, ?_⟩
      · obtain ⟨k', v⟩ := p
        obtain ⟨hP, hv⟩ := hg k' v hp
        refine (eq_good n (hF.1 k' hP) K).bind fun c hc => ?_
        cases c
        · have hne : K ≠ k' := fun h => by simp_all
          exact Good.pure ⟨rfl, fun h => absurd h.symm hne, fun _ => rfl⟩
        · obtain rfl := hc.1 rfl
          exact (update_good hn (fun k hk => ha k (.tail _ hk)) hd hκ' he hv).bind fun R hR =>
            Good.pure ⟨rfl, fun _ => hR, fun h => absurd rfl h⟩
      · refine ⟨hF.1, .inl ⟨g', rfl, fun v u hvu => ?_, fun v hv => ?_, by rw [hz.map fun _ _ h => h.1]; exact hgn⟩⟩
        · obtain ⟨⟨k', v0⟩, hp, e1, h2, h3⟩ := hz.right _ hvu
          simp only at e1 h2 h3
          subst e1
          obtain ⟨hP, hv0⟩ := hg _ _ hp
          refine ⟨hP, ?_⟩
          by_cases hk : v = K
          · subst hk
            simp only [D.get_mk, ite_true]
            exact (h2 rfl).get
          · obtain rfl := h3 hk
            simpa [hk] using hv0
        · obtain ⟨u, hu⟩ := hc v hv
          obtain ⟨⟨k', u'⟩, hq, e1, -⟩ := hz.left _ hu
          simp only at e1
          exact ⟨u', e1 ▸ hq⟩
    · -- kept unevaluated over a finite set: not one `update` keeps so
      cases S with
      | lazy d => simp only [Ctx.update, hS.2.1 d rfl]; exact Good.unknown
      | _ => exact Good.unknown
  | _ :: _, .atom, _, _, _, hd, _, _, _ | _ :: _, .set _, _, _, _, hd, _, _, _
  | _ :: _, .bool, _, _, _, hd, _, _, _ => hd.elim

theorem Holds.force {j k δ κ e R i} (hi : i ≤ k) (hij : i ≤ j) (h : Holds χ w j k δ κ e R) :
    Good ((tie (.classical χ) w i).force R) (Holds χ w j k δ κ e) := FitsD.force hi hij h

/-- A Boolean as its denotation says. -/
theorem holds_bool {j k δ e} {p : Prop} {b : Bool} (hd : den δ e = ⟨.bool, p⟩) (hb : b = true ↔ p) :
    Holds χ w j k δ .bool e (.bool b) := ⟨p, hd, b, rfl, hb⟩

theorem asBool_good {j k δ e} {r : M Val} (h : Good r (Holds χ w j k δ .bool e)) :
    Good (r >>= asBool) (· = true ↔ (den δ e).holds) :=
  h.bind fun _ ⟨p, dp, b, e, hb⟩ => by rw [e]; exact Good.pure (by simpa [D.holds, dp] using hb)

/-- The set a binder ranges over, in order. -/
theorem set_arg_good {j k ρ δ s n σ κ} (h : Good (sem (.classical χ) w n σ ρ s) (Holds χ w j k δ (.set κ) s)) :
    Good ((tie (.classical χ) w n).ev σ ρ s >>= (tie (.classical χ) w n).force)
      fun S => Holds χ w j k δ (.set κ) s S ∧ Canon S :=
  Good.bind (Φ := fun S => Holds χ w j k δ (.set κ) s S ∧ Canon S)
    (fun k => let ⟨S, e, hS⟩ := h k; ⟨S, e, hS, sem_canon e⟩)
    fun S ⟨⟨P, d, hA⟩, hc⟩ => by rw [force_pure _ (.inr hA.isSet)]; exact Good.pure ⟨⟨P, d, hA⟩, hc⟩

/-- `f[a]`: the function is not forced. -/
theorem strictApp_good {σ ρ f a n} {Φf Φa Ψ : Val → Prop}
    (hf : Good (sem (.classical χ) w n σ ρ f) Φf) (ha : Good (sem (.classical χ) w n σ ρ a) Φa)
    (hs : ∀ F A, Φf F → Φa A → Good ((tie (.classical χ) w n).app F A) Ψ) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ "app" [f, a]) Ψ := by
  unfold Ctx.op.strictOp
  have two : ∀ {g : Expr → M Val}, [f, a].mapM g = (do let F ← g f; let A ← g a; pure [F, A]) := by
    intro g; simp [List.mapM_cons]
  simp only [two, bind_assoc]
  refine (operand_good hf).bind fun F hF => (operand_good ha).bind fun A hA => ?_
  simp only [pure_bind, beq_self_eq_true, ite_true]
  rw [strict_two _ (by decide) (by decide) (by decide)]
  exact hs F A hF hA

theorem ok_bind {α β : Type} {m : M α} {f : α → M β} {b} (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem ok_map {α β : Type} {m : M α} {f : α → β} {b} (h : (f <$> m) = .ok b) : ∃ a, m = .ok a ∧ b = f a := by
  cases m with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

/-- A value as `Φ` says, where there is one, and as `Ψ`. -/
theorem Good.and_ok {α : Type} {r : M α} {Φ Ψ : α → Prop} (h : Good r Φ) (h' : ∀ a, r = .ok a → Ψ a) :
    Good r fun a => Φ a ∧ Ψ a :=
  fun kn => let ⟨a, e, ha⟩ := h kn; ⟨a, e, ha, h' a e⟩

theorem sem_succ_ok {n σ ρ e R} (h : sem (.classical χ) w (n + 1) σ ρ e = .ok R) :
    ∃ R', (tie (.classical χ) w n).eval σ ρ e = .ok R' ∧ R = R'.canon := by
  change Val.canon <$> (tie (.classical χ) w n).eval σ ρ e = _ at h
  exact ok_map h

/-- `EXCEPT` down paths of a key at least, of a function enumerated:
enumerated, where it has a value. -/
theorem update_fcn (c : Ctx) (σ ρ) : ∀ {us : List (List Expr × Expr)}, us ≠ [] → (∀ u ∈ us, u.1 ≠ []) →
    ∀ {v R}, (∃ g, v = .fcn g) → us.foldlM (fun v (path, e) => do c.update σ ρ v (← path.mapM (c.ev σ ρ)) e) v = .ok R →
      ∃ g, R = .fcn g
  | [], h, _, _, _ => absurd rfl h
  | (p, e) :: us, _, hp, v, R => by
    intro ⟨g, hg⟩ h
    subst hg
    rw [List.foldlM_cons] at h
    obtain ⟨v', h1, h2⟩ := ok_bind h
    obtain ⟨ks, hks, h1⟩ := ok_bind h1
    have hv' : ∃ g, v' = .fcn g := by
      obtain ⟨t, p', rfl⟩ : ∃ t p', p = t :: p' := by
        cases p with
        | nil => exact absurd rfl (hp _ (.head _))
        | cons t p' => exact ⟨t, p', rfl⟩
      rw [List.mapM_cons] at hks
      obtain ⟨K, -, hks⟩ := ok_bind hks
      obtain ⟨Ks, -, hks⟩ := ok_bind hks
      cases hks
      simp only [Ctx.update] at h1
      obtain ⟨g', -, h1⟩ := ok_bind h1
      cases h1; exact ⟨_, rfl⟩
    cases us with
    | nil => cases h2; exact hv'
    | cons u us => exact update_fcn c σ ρ (List.cons_ne_nil _ _) (fun u hu => hp u (.tail _ hu)) hv' h2

/-- A `Table`'s value, where it has one, is a function enumerated. -/
theorem Table.fcn {ρ e} (h : Table w ρ e) : ∀ n σ R, sem (.classical χ) w n σ ρ e = .ok R → ∃ g, R = .fcn g := by
  induction h with
  | @tuple ρ ts hb =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      obtain ⟨R', h, rfl⟩ := sem_succ_ok hR
      change (tie _ w n).op σ ρ "<<>>" ts = _ at h
      rw [op_strict _ (hb.lookup n) (by simp [special])] at h
      unfold Ctx.op.strictOp at h
      obtain ⟨vs, -, h⟩ := ok_bind h
      obtain ⟨vs', -, h⟩ := ok_bind h
      cases h
      exact ⟨_, canon_fcn _⟩
  | record =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      obtain ⟨R', h, rfl⟩ := sem_succ_ok hR
      obtain ⟨g, -, h⟩ := ok_bind h
      unfold Ctx.mkFcn at h
      obtain ⟨g', -, rfl⟩ := ok_map h
      exact ⟨_, canon_fcn _⟩
  | except _ hu hp ihf =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      obtain ⟨R', h, rfl⟩ := sem_succ_ok hR
      obtain ⟨F, hF, h⟩ := ok_bind h
      obtain ⟨F0, hF0, hF⟩ := ok_bind hF
      obtain ⟨g0, rfl⟩ := ihf n σ F0 hF0
      cases hF
      obtain ⟨g, rfl⟩ := update_fcn _ _ _ hu hp ⟨g0, rfl⟩ h
      exact ⟨_, canon_fcn _⟩
  | @ite ρ p a b hb _ _ iha ihb =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      obtain ⟨R', h, rfl⟩ := sem_succ_ok hR
      change (tie _ w n).op σ ρ "IF" [p, a, b] = _ at h
      rw [op_if _ (hb.lookup n)] at h
      obtain ⟨c, -, h⟩ := ok_bind h
      cases c
      · obtain ⟨g, rfl⟩ := ihb n σ _ h; exact ⟨_, canon_fcn _⟩
      · obtain ⟨g, rfl⟩ := iha n σ _ h; exact ⟨_, canon_fcn _⟩
  | letIn _ ih =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      obtain ⟨R', h, rfl⟩ := sem_succ_ok hR
      obtain ⟨g, rfl⟩ := ih n σ _ h
      exact ⟨_, canon_fcn _⟩

/-- A recursive function, kept unevaluated, to values settled: where its
body at each `(j', k')` below `(j, k)`, the same level less deep or a
lower level, with the function as claimed there, is as claimed there and
settled, the function is as claimed at `(j, k)`. By induction on the
level, then on the depth: below the depth, the function the body applies
is as claimed, and so is a value settled at any depth. -/
theorem recfcn_fits {κ j k S x e ρ σ} {P : Val → Prop} {G : Val → Den κ}
    (hP : ∀ v, P v → v.atom) (hS : Atoms χ w j S P) (hn : ∀ l, S = .set l → l.Nodup)
    (ih : ∀ j' k', (j' = j ∧ k' < k) ∨ (j' < j ∧ k' ≤ j') →
      ∀ F, Fits χ w j' k' (.fcn κ) (P, G) F → F = .lazy (.fcn S x e ρ σ) → ∀ i ≤ k', ∀ a, P a →
      Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val F) :: ρ) e)
        fun R => Fits χ w j' k' κ (G a) R ∧ Settled κ R) :
    Fits χ w j k (.fcn κ) (P, G) (.lazy (.fcn S x e ρ σ)) := by
  -- Below `j`, at each level, by induction on it, then on the depth.
  have E : ∀ j', j' < j → ∀ i < j', ∀ a, P a →
      Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x e ρ σ))) :: ρ) e)
        fun R => Fits χ w j' j' κ (G a) R ∧ Settled κ R := by
    intro j'
    induction j' using Nat.strongRecOn with
    | _ j' ihj =>
      intro hj i
      induction i using Nat.strongRecOn with
      | _ i ihi =>
        intro hi a ha
        have hF : Fits χ w j' i (.fcn κ) (P, G) (.lazy (.fcn S x e ρ σ)) :=
          ⟨hP, .inr ⟨S, x, e, ρ, σ, rfl, hS.mono (by omega), hn,
            fun i' hi' a' ha' => (ihi i' hi' (by omega) a' ha').imp fun _ h => h.1.settled h.2,
            fun i' hi' a' ha' => (ihj (j' - 1) (by omega) (by omega) i' hi' a' ha').imp fun _ h => h.1⟩⟩
        exact (ih j' i (.inr ⟨hj, by omega⟩) _ hF rfl i (Nat.le_refl _) a ha).imp
          fun _ h => ⟨h.1.settled h.2, h.2⟩
  -- At `j`, below `k`, by induction on the depth.
  have K : ∀ i < k, ∀ a, P a →
      Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x e ρ σ))) :: ρ) e)
        fun R => Fits χ w j k κ (G a) R ∧ Settled κ R := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ihi =>
      intro hi a ha
      have hF : Fits χ w j i (.fcn κ) (P, G) (.lazy (.fcn S x e ρ σ)) :=
        ⟨hP, .inr ⟨S, x, e, ρ, σ, rfl, hS, hn,
          fun i' hi' a' ha' => (ihi i' hi' (by omega) a' ha').imp fun _ h => h.1.settled h.2,
          fun i' hi' a' ha' => (E (j - 1) (by omega) i' hi' a' ha').imp fun _ h => h.1⟩⟩
      exact (ih j i (.inl ⟨rfl, hi⟩) _ hF rfl i (Nat.le_refl _) a ha).imp
        fun _ h => ⟨h.1.settled h.2, h.2⟩
  exact ⟨hP, .inr ⟨S, x, e, ρ, σ, rfl, hS, hn, fun i hi a ha => (K i hi a ha).imp fun _ h => h.1,
    fun i hi a ha => (E (j - 1) (by omega) i hi a ha).imp fun _ h => h.1⟩⟩

/-- `CHOOSE` from a set kept unevaluated, those `Q` holds of, where
`sat` is decided: the choice. -/
theorem choose_none_good {sat : Val → M Bool} {Q : Val → Prop}
    (hQ : decided sat → ∀ v, sat v = .ok true ↔ Q v) (hex : ∃ v, Q v) :
    Good ((Oracle.classical χ).choose sat none) (· = χ Q) := by
  simp only [Oracle.classical]
  split
  case isFalse => exact Good.unknown
  rename_i hd
  obtain ⟨v0, hv0⟩ := hex
  rw [ite_eq_left ⟨v0, (hQ hd v0).2 hv0⟩]
  exact Good.pure (congrArg χ (funext fun v => propext (hQ hd v)))

/-- `CHOOSE` among the elements of an enumerated set of a kind a test
keeps, those whose members satisfy `R`: χ's choice of a value that
represents one, read back, as the element it is equal to. -/
theorem choose_elems_good (hχ : Chooses χ) {j k κ} {l : List Val} {S : Den (.set κ)} {R : Den κ → Prop}
    (hl : Elems (Fits χ w j k κ) l (Den.mem κ S)) (sat) {r : List Val}
    (h1 : ∀ u ∈ r, u ∈ l ∧ ∀ y, Fits χ w j k κ y u → Den.mem κ S y → R y)
    (h2 : ∀ u ∈ l, u ∈ r ∨ ∀ y, Fits χ w j k κ y u → Den.mem κ S y → ¬ R y)
    (hex : ∃ y, Den.mem κ S y ∧ R y) (hrep : ∀ y, Den.mem κ S y → ∃ v, Den.Rep κ v y) :
    Good ((Oracle.classical χ).choose sat (some r))
      (Fits χ w j k κ (Den.ofVal κ (χ fun v => ∃ y, Den.mem κ S y ∧ R y ∧ Den.Rep κ v y))) := by
  -- The elements kept are those as members that satisfy `R`.
  have kept : ∀ u ∈ r, ∃ y, Fits χ w j k κ y u ∧ Den.mem κ S y ∧ R y := fun u hu =>
    let ⟨hu, hR⟩ := h1 u hu; let ⟨y, hy, hF⟩ := hl.1 u hu; ⟨y, hF, hy, hR y hF hy⟩
  have keeps : ∀ y u, Den.mem κ S y → R y → u ∈ l → Fits χ w j k κ y u → u ∈ r :=
    fun y u hy hR hu hF => (h2 u hu).resolve_right fun h => h y hF hy hR
  generalize hX : (fun v => ∃ y, Den.mem κ S y ∧ R y ∧ Den.Rep κ v y) = X
  obtain ⟨y0, hy0, hR0⟩ := hex
  obtain ⟨v0, hv0⟩ := hrep y0 hy0
  have hc : X (χ X) := hχ X ⟨v0, hX ▸ ⟨y0, hy0, hR0, hv0⟩⟩
  rw [← hX] at hc
  obtain ⟨yc, hyc, hRc, hrc⟩ := hc
  obtain ⟨uc, huc, hFc⟩ := hl.2 yc hyc
  have hrc' := keeps yc uc hyc hRc huc hFc
  -- What it takes is as the member it represents, read back.
  have fits : ∀ u y, Fits χ w j k κ y u → Den.Rep κ (χ X) y → Fits χ w j k κ (Den.ofVal κ (χ X)) u :=
    fun u y hF hr => Fits.congr (Den.eqv_symm (Den.ofVal_rep hr)) hF
  cases r with
  | nil => cases hrc'
  | cons z rest =>
  simp only [Oracle.classical]
  split
  case isFalse => exact Good.unknown
  rename_i hcond
  refine Good.pure ?_
  by_cases hg : (z :: rest).all Val.ground = true
  · have hg' : ∀ u ∈ z :: rest, u.ground := fun u hu => List.all_eq_true.1 hg u hu
    -- With nothing kept unevaluated, χ chooses among the values that represent them.
    have ep : (fun v => ∃ u ∈ z :: rest, v.feq u = true) = X := by
      rw [← hX]
      funext v
      apply propext
      constructor
      · rintro ⟨u, hu, e⟩
        obtain ⟨y, hF, hy, hR⟩ := kept u hu
        exact ⟨y, hy, hR, (Fits.feq hF (hg' u hu) v).1 e⟩
      · rintro ⟨y, hy, hR, hr⟩
        obtain ⟨u, hu, hF⟩ := hl.2 y hy
        have hur := keeps y u hy hR hu hF
        exact ⟨u, hur, (Fits.feq hF (hg' u hur) v).2 hr⟩
    rw [ep]
    cases hfind : (z :: rest).find? (Val.feq (χ X)) with
    | none =>
      obtain ⟨yc', hF', -, -⟩ := kept uc hrc'
      exact absurd ((Fits.feq hFc (hg' uc hrc') (χ X)).2 (by rw [← hX]; exact hrc))
        (by simpa using List.find?_eq_none.1 hfind uc hrc')
    | some u =>
      have hu := List.mem_of_find?_eq_some hfind
      obtain ⟨y, hF, -, -⟩ := kept u hu
      exact fits u y hF ((Fits.feq hF (hg' u hu) (χ X)).1 (List.find?_some hfind))
  · -- Else one element is kept: the one the chosen member has.
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp [hg] at hcond
    subst hrest
    have hz : uc = z := List.mem_singleton.1 hrc'
    subst hz
    have : ((List.find? (Val.feq (χ fun v => ∃ u ∈ [uc], v.feq u = true)) [uc]).getD uc) = uc := by
      cases h : List.find? (Val.feq (χ fun v => ∃ u ∈ [uc], v.feq u = true)) [uc] with
      | none => rfl
      | some u => exact List.mem_singleton.1 (List.mem_of_find?_eq_some h)
    rw [this]
    exact fits uc yc hFc (by rw [← hX]; exact hrc)


/-! ## The kinds `δ` gives -/

theorem den_lit {δ : DEnv} {ts κ} (h : δ.kind (.op "{}" ts) = .set κ) :
    den δ (.op "{}" ts) = D.lit κ (dens δ ts) := by
  simp only [den, h, Kind.elem]

theorem den_tuple {δ : DEnv} {ts κ} (h : δ.kind (.op "<<>>" ts) = .fcn κ) :
    den δ (.op "<<>>" ts) = D.table κ ((keys ts.length).zip (dens δ ts)) := by
  simp only [den, h, Kind.elem]

theorem den_record {δ : DEnv} {fields κ} (h : δ.kind (.record fields) = .fcn κ) :
    den δ (.record fields) = D.table κ (denFields δ fields) := by
  simp only [den, h, Kind.elem]

theorem den_map {δ : DEnv} {x s e κ κ' S} (hs : den δ s = ⟨.set κ, S⟩) (h : δ.kind (.bind .map x s e) = .set κ') :
    den δ (.bind .map x s e) = ⟨.set κ', fun z => ∃ y, Den.mem κ S y ∧ den (δ.bind x ⟨κ, y⟩) e = ⟨κ', z⟩⟩ := by
  simp only [den, hs]
  generalize δ.kind (.bind .map x s e) = K at h ⊢
  subst h; rfl

theorem den_fcn {δ : DEnv} {x s e κ} (h : δ.kind (.bind .fcn x s e) = .fcn κ) :
    den δ (.bind .fcn x s e) = ⟨.fcn κ, (((den δ s).get (.set .atom),
      fun v => (den (δ.bind x ⟨.atom, v⟩) e).get κ) : (Val → Prop) × (Val → Den κ))⟩ := by
  simp only [den]
  generalize δ.kind (.bind .fcn x s e) = K at h ⊢
  subst h; rfl

theorem den_recfcn {δ : DEnv} {x s e κ} (h : δ.kind (.bind .recfcn x s e) = .fcn κ) :
    den δ (.bind .recfcn x s e) = ⟨.fcn κ, (((den δ s).get (.set .atom),
      D.fix κ ((den δ s).get (.set .atom)) fun F v =>
        (den ((δ.bind "$self" ⟨.fcn κ, F⟩).bind x ⟨.atom, v⟩) e).get κ) : (Val → Prop) × (Val → Den κ))⟩ := by
  simp only [den]
  generalize δ.kind (.bind .recfcn x s e) = K at h ⊢
  subst h; rfl

theorem D.get_of {κ} {x : D} {d : Den κ} (h : x = ⟨κ, d⟩) : x.get κ = d := by subst h; simp

/-- An answer as claimed of each of some values, where there is one. -/
theorem Good.forall {α β : Type} {r : M α} {A : β → Prop} {Φ : β → α → Prop} (h0 : ∃ y, A y)
    (h : ∀ y, A y → Good r (Φ y)) : Good r fun a => ∀ y, A y → Φ y a := fun kn =>
  let ⟨y0, hy0⟩ := h0; let ⟨a, e, _⟩ := h y0 hy0 kn; ⟨a, e, fun y hy => (h y hy).ok e⟩

variable (χ w) in
/-- The fragment's theorem at `(j, k)`: an expression of the fragment at
`(j, k)`, at each depth up to `k`, is `unknown` or has a value as its
denotation says at `(j, k)`. -/
def Sound (j k : Nat) : Prop := ∀ {ρ δ κ e}, Frag χ w j k ρ δ κ e →
  ∀ n ≤ k, ∀ σ, Good (sem (.classical χ) w n σ ρ e) (Holds χ w j k δ κ e)

/-- The arms of a `CASE` whose guards are true, as the evaluator takes
them: none, where no guard holds; else the first is the denotation's. -/
theorem taken_spec {δ : DEnv} : ∀ (arms : List (Expr × Expr)) (gs : List Bool),
    Zip (fun pa b => b = true ↔ (den δ pa.1).holds) arms gs →
    (((arms.zip gs).filter (·.2)).map (·.1.2) = [] → ∀ pa ∈ arms, ¬ (den δ pa.1).holds) ∧
    (∀ e es, ((arms.zip gs).filter (·.2)).map (·.1.2) = e :: es → ∀ d, denArms δ d arms = den δ e) ∧
    (∀ e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), ∃ pa ∈ arms, (den δ pa.1).holds ∧ pa.2 = e)
  | [], [], _ => by simp
  | [], _ :: _, ⟨h, _⟩ | _ :: _, [], ⟨h, _⟩ => by simp at h
  | (p, a) :: l, g :: gs, ⟨hl, hz⟩ => by
    have hg : g = true ↔ (den δ p).holds := hz ((p, a), g) (.head _)
    obtain ⟨ih1, ih2, ih3⟩ := taken_spec l gs ⟨by simpa using hl, fun q hq => hz q (.tail _ hq)⟩
    cases g
    · have hp : ¬ (den δ p).holds := fun h => nomatch hg.2 h
      have hf : (((p, a) :: l).zip (false :: gs)).filter (·.2) = (l.zip gs).filter (·.2) := by
        simp
      rw [hf]
      refine ⟨fun h pa hpa => ?_, fun e es h d => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.1 hpa with rfl | hpa
        · exact hp
        · exact ih1 h pa hpa
      · simp only [denArms, hp, ite_false]; exact ih2 e es h d
      · obtain ⟨pa, hpa, h⟩ := ih3 e he; exact ⟨pa, .tail _ hpa, h⟩
    · have hp : (den δ p).holds := hg.1 rfl
      have hf : (((p, a) :: l).zip (true :: gs)).filter (·.2) = ((p, a), true) :: (l.zip gs).filter (·.2) := by
        simp
      rw [hf, List.map_cons]
      refine ⟨fun h => absurd h (List.cons_ne_nil _ _), fun e es h d => ?_, fun e he => ?_⟩
      · obtain ⟨rfl, -⟩ := List.cons.inj h
        simp only [denArms, hp, ite_true]
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, .head _, hp, rfl⟩
        · obtain ⟨pa, hpa, h⟩ := ih3 e he; exact ⟨pa, .tail _ hpa, h⟩

theorem denArms_none {δ : DEnv} {d : D} : ∀ {arms : List (Expr × Expr)}, (∀ pa ∈ arms, ¬ (den δ pa.1).holds) →
    denArms δ d arms = d
  | [], _ => by simp only [denArms]
  | (p, a) :: l, h => by
    simp only [denArms, h (p, a) (.head _), ite_false]; exact denArms_none fun q hq => h q (.tail _ hq)

/-- An answer of `allOf` where each operand answers. -/
theorem allOf_known {l : List (M Bool)} (h : ∀ r ∈ l, Good r fun _ => True) : Good (allOf l) fun _ => True := by
  have := allOf_good (l.map fun r => (r, r = .ok true)) fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    rcases (h r hr).cases with ⟨b, rfl, -⟩ | ⟨why, rfl⟩
    · exact Good.pure (by cases b <;> simp)
    · exact Good.unknown
  simp only [List.map_map, Function.comp_def, List.map_id'] at this
  exact this.imp fun _ _ => trivial

/-- A set of the fragment is no unbounded quantifier's `$any`: a name `$any` bound is one of the world's. -/
theorem Frag.unbind_none {χ w j k ρ δ κ s} (hs : Frag χ w j k ρ δ κ s) (n : Nat) (b : Binder) (x : String)
    (body : Expr) : (tie (.classical χ) w n).unbind ρ b x s body = none := by
  by_cases hsa : s = .name "$any"
  · subst hsa
    have hl : ((tie (.classical χ) w n).lookup ρ "$any").isSome = true := by
      cases hs with
      | val hl _ => simp [Ctx.lookup, hl]
      | defn hl _ _ => unfold Ctx.lookup; rw [tie_w]; simp [hl]
    cases b <;> simp [Ctx.unbind, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.1 hl]
  · exact Ctx.unbind_of_ne _ ρ b x body hsa

/-- A case of the fragment at `(j, k)`. -/
local macro "fragcase" : tactic =>
  `(tactic| (intro hj hk; subst hj hk; try simp only [eq_self_iff_true, true_implies] at *))

/-- The theorem at `(j, k)`, by induction on the expression, given it at
each `(j', k')` below: a lower level, or the same level less deep. -/
theorem Frag.sound_step {j k} (hkj : k ≤ j) (ihj : ∀ j' < j, ∀ k' ≤ j', Sound χ w j' k')
    (ihk : ∀ k' < k, Sound χ w j k') :
    ∀ {j₀ k₀ ρ δ κ e}, Frag χ w j₀ k₀ ρ δ κ e → j = j₀ → k = k₀ →
      ∀ n ≤ k, ∀ σ, Good (sem (.classical χ) w n σ ρ e) (Holds χ w j k δ κ e) := by
  intro j₀ k₀ ρ δ κ e h
  induction h with
  | int _ | str _ | bool _ =>
    fragcase
    exact sem_good fun n hnN σ => Good.pure ⟨_, by simp only [den], rfl, rfl⟩
  | val hx hV =>
    fragcase
    exact sem_good fun n hnN σ => by
      simp only [Ctx.eval, Ctx.lookup, hx]
      exact Good.pure hV
  | @defn _ _ ρ' _ x d ρ'' _ _ hx _ hd ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hx : (tie (.classical χ) w n).lookup ρ' x = some (.expr d ρ'') := by
      unfold Ctx.lookup; rw [tie_w]; exact hx
    simp only [Ctx.eval, hx]
    exact (ih n (by omega) σ).imp fun R hR => (Holds.congr (by simp only [den, hd])).2 hR
  | letIn _ ih =>
    fragcase
    exact sem_good fun n hnN σ => (ih n (by omega) σ).imp fun R hR => (Holds.congr (by simp only [den])).2 hR
  | @call _ _ ρ' _ o args ps body ρ'' _ _ hx hn _ hd ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hx : (tie (.classical χ) w n).lookup ρ' o = some (.op ps body ρ'') := by
      unfold Ctx.lookup; rw [tie_w]; exact hx
    have hargs : args.map ((tie (.classical χ) w n).arg ρ') = args.map (argDef w ρ') :=
      List.map_congr_left fun a _ => arg_eq _ (tie_w ..) ρ' a
    show Good ((tie _ w n).op σ ρ' o args) _
    rw [op_call _ hx]
    simp only [hn, bne_self_eq_false, Bool.false_eq_true, ite_false, hargs]
    exact (ih n (by omega) σ).imp fun R hR => (Holds.congr hd).2 hR
  | @letOp _ _ ρ' δ' f ps d body _ hp _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have : ps.isEmpty = false := by cases ps <;> simp_all
    simp only [Ctx.eval, this, Bool.false_eq_true, ite_false]
    exact (ih n (by omega) σ).imp fun R hR => (Holds.congr (by cases ps <;> simp_all [den])).2 hR
  | @lit _ _ ρ' δ' ts κ hl hk _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp_good (by decide) (fun t ht => ih t ht n hn σ) (fun _ _ h => h.force hn (by omega)) fun vs hz => ?_
    refine (fits_mkSet n hn hkj (Q := fun y => D.mk κ y ∈ dens δ' ts) ⟨fun u hu => ?_, fun y hy => ?_⟩).imp
      fun R hR => ⟨_, den_lit hk, hR⟩
    · obtain ⟨t, ht, y, dy, hF⟩ := hz.right u hu
      exact ⟨y, by rw [dens_eq]; exact List.mem_map.2 ⟨t, ht, dy⟩, hF⟩
    · rw [dens_eq] at hy
      obtain ⟨t, ht, d⟩ := List.mem_map.1 hy
      obtain ⟨u, hu, y', d', hF⟩ := hz.left t ht
      rw [d'] at d
      obtain rfl := D.mk_inj d
      exact ⟨u, hu, hF⟩
  | cup hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega))
      (fun _ h => h.force hn (by omega)) fun A B ⟨S, dS, hA⟩ ⟨T, dT, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (Fits.cup_good n hn hkj hA hB).imp fun R hR => ⟨_, by simp [den, dS, dT, D.setOp], hR⟩
  | cap hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega))
      (fun _ h => h.force hn (by omega)) fun A B ⟨S, dS, hA⟩ ⟨T, dT, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (Fits.cap_good n hn hkj hA hB).imp fun R hR => ⟨_, by simp [den, dS, dT, D.setOp], hR⟩
  | diff hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega))
      (fun _ h => h.force hn (by omega)) fun A B ⟨S, dS, hA⟩ ⟨T, dT, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (Fits.diff_good n hn hkj hA hB).imp fun R hR => ⟨_, by simp [den, dS, dT, D.setOp], hR⟩
  | @eq _ _ ρ' δ' a b κ hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_eq_same _ (hl.lookup n)]
    split
    · rename_i hs
      cases Expr.eq_of_same _ hs
      exact Good.pure (holds_bool (p := Den.eqv _ (den δ' a).d ((den δ' a).get (den δ' a).κ))
        (by simp only [den]) (by simp [Den.eqv_refl]))
    · refine eqOp_good (by decide) (by decide) ?_
      exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega))
        (fun _ h => h.force hn (by omega)) fun A B ⟨d, dA, hA⟩ ⟨d', dB, hB⟩ => by
          rw [strict_two _ (by decide) (by decide) (by decide)]
          exact (Fits.eq_good n hn (by omega) d d' A B hA hB).map fun c hc => holds_bool (by
            simp only [den]; generalize den δ' a = X at dA; subst dA; simp only [dB, D.get_mk]) hc
  | mem hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega))
      (fun _ h => h.force hn (by omega)) fun A B ⟨d, dA, hA⟩ ⟨S, dB, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (Fits.mem_good n hn (by omega) hA hB).map fun c hc => holds_bool (by
          simp only [den]; generalize den _ _ = X at dA; subst dA; simp only [dB, D.get_mk]) hc
  | @sub _ _ ρ' δ' a b κ hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega))
      (fun _ h => h.force hn (by omega)) fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2, Ctx.subseteq]
        have dS : den δ' (.op "\\subseteq" [a, b]) = ⟨.bool, ∀ v, Den.mem κ P v → Den.mem κ Q v⟩ := by
          simp only [den]; generalize den δ' a = X at dP; subst dP; simp only [dQ, Kind.elem, D.get_mk]
        rcases hA.cases_set with ⟨l, rfl⟩ | ⟨rfl, s, rfl⟩
        · exact (elems_all n (Fits.elems hA) fun u y hF _ => Fits.mem_good n hn (by omega) hF hB).map
            fun c hc => holds_bool dS hc
        · exact (all_good n (by omega) hA fun v _ => Atoms.mem hB (by omega) v).map fun c hc =>
            holds_bool dS hc
  | @and _ _ ρ' δ' p q hl _ _ ihp ihq =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_conn _ (hl.lookup n) (by simp)]
    unfold connective
    have hx : Good ((tie _ w n).ev σ ρ' p >>= asBool) _ := asBool_good (ihp n hn σ)
    have hy : Good ((tie _ w n).ev σ ρ' q >>= asBool) _ := asBool_good (ihq n hn σ)
    generalize (tie _ w n).ev σ ρ' p >>= asBool = x at hx ⊢
    generalize (tie _ w n).ev σ ρ' q >>= asBool = y at hy ⊢
    refine Good.map (Φ := fun b => b = true ↔ (den δ' p).holds ∧ (den δ' q).holds)
      (boolean_good ?_)
      fun b hb => holds_bool (δ := δ') (e := .op "/\\" [p, q]) (by simp only [den]; exact rfl) (by simpa [D.holds] using hb)
    have := allOf_good [(x, (den δ' p).holds), (y, (den δ' q).holds)] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hx, hy⟩)
    simp only [List.map_cons, List.map_nil] at this
    simpa using this
  | @or _ _ ρ' δ' p q hl _ _ ihp ihq =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_conn _ (hl.lookup n) (by simp)]
    unfold connective
    have hx : Good ((tie _ w n).ev σ ρ' p >>= asBool) _ := asBool_good (ihp n hn σ)
    have hy : Good ((tie _ w n).ev σ ρ' q >>= asBool) _ := asBool_good (ihq n hn σ)
    generalize (tie _ w n).ev σ ρ' p >>= asBool = x at hx ⊢
    generalize (tie _ w n).ev σ ρ' q >>= asBool = y at hy ⊢
    refine Good.map (Φ := fun b => b = true ↔ (den δ' p).holds ∨ (den δ' q).holds)
      (boolean_good ?_)
      fun b hb => holds_bool (δ := δ') (e := .op "\\/" [p, q]) (by simp only [den]; exact rfl) (by simpa [D.holds] using hb)
    have := anyOf_good [(x, (den δ' p).holds), (y, (den δ' q).holds)] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hx, hy⟩)
    simp only [List.map_cons, List.map_nil] at this
    simpa using this
  | @not _ _ ρ' δ' p hl _ ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (ihp n hn σ) (fun _ h => h.force hn (by omega)) fun A ⟨_, dp, a, ea, ha⟩ => by
      subst ea
      rw [strict_one _ (by decide) (by decide) (by decide)]
      exact Good.pure (holds_bool (δ := δ') (e := .op "~" [p]) (b := !a) (by simp only [den]; exact rfl) (by
        rw [D.holds, D.get_of dp]
        exact ⟨fun h hp => by simp [ha.2 hp] at h, fun h => by
          cases a
          · rfl
          · exact absurd (ha.1 rfl) h⟩))
  | @imp _ _ ρ' δ' p q hl _ _ ihp ihq =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_conn _ (hl.lookup n) (by simp)]
    unfold connective
    have hx : Good ((tie _ w n).ev σ ρ' p >>= asBool) _ := asBool_good (ihp n hn σ)
    have hy : Good ((tie _ w n).ev σ ρ' q >>= asBool) _ := asBool_good (ihq n hn σ)
    generalize (tie _ w n).ev σ ρ' p >>= asBool = x at hx ⊢
    generalize (tie _ w n).ev σ ρ' q >>= asBool = y at hy ⊢
    refine Good.map (Φ := fun b => b = true ↔ ((den δ' p).holds → (den δ' q).holds))
      (boolean_good ?_)
      fun b hb => holds_bool (δ := δ') (e := .op "=>" [p, q]) (by simp only [den]; exact rfl) (by simpa [D.holds] using hb)
    have := anyOf_good [((! ·) <$> x, ¬ (den δ' p).holds), (y, (den δ' q).holds)] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hx.map fun b hb => by cases b <;> simp_all, hy⟩)
    simp only [List.map_cons, List.map_nil] at this
    exact this.imp fun b hb => by rw [hb]; simp only [List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]; exact ⟨fun h hp => h.resolve_left (Classical.not_not.2 hp),
        fun h => (Classical.em _).elim (fun hp => .inr (h hp)) .inl⟩
  | @iff _ _ ρ' δ' p q hl _ _ ihp ihq =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (ihp n hn σ) (ihq n hn σ) (fun _ h => h.force hn (by omega))
      (fun _ h => h.force hn (by omega)) fun A B ⟨_, dp, a, ea, ha⟩ ⟨_, dq, b, eb, hb⟩ => by
        subst ea eb
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact Good.pure (holds_bool (δ := δ') (e := .op "<=>" [p, q]) (b := a == b) (by simp only [den]; exact rfl) (by
          rw [D.holds, D.get_of dp, D.holds, D.get_of dq]
          cases a <;> cases b <;> simp_all))
  | @neq _ _ ρ' δ' a b κ hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_neq_same _ (hl.lookup n)]
    split
    · rename_i hs
      cases Expr.eq_of_same _ hs
      exact Good.pure (holds_bool (p := ¬ Den.eqv _ (den δ' a).d ((den δ' a).get (den δ' a).κ))
        (by simp only [den]) (by simp [Den.eqv_refl]))
    · refine eqOp_good (by decide) (by decide) ?_
      exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega))
        (fun _ h => h.force hn (by omega)) fun A B ⟨d, dA, hA⟩ ⟨d', dB, hB⟩ => by
          rw [strict_two _ (by decide) (by decide) (by decide)]
          refine ((Fits.eq_good n hn (by omega) d d' A B hA hB).map (Ψ := fun c => c = true ↔ ¬ Den.eqv κ d d')
            fun c hc => by cases c <;> simp_all).map fun c hc => holds_bool (by
            simp only [den]; generalize den δ' a = X at dA; subst dA; simp only [dB, D.get_mk]) hc
  | notin hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega))
      (fun _ h => h.force hn (by omega)) fun A B ⟨d, dA, hA⟩ ⟨S, dB, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        refine ((Fits.mem_good n hn (by omega) hA hB).map (Ψ := fun c => c = true ↔ ¬ Den.mem _ S d)
          fun c hc => by cases c <;> simp_all).map fun c hc => holds_bool (by
          simp only [den]; generalize den _ _ = X at dA; subst dA; simp only [dB, D.get_mk]) hc
  | @len _ _ ρ' δ' s κ hl _ hseq ihs =>
    fragcase
    obtain ⟨m, hm⟩ := hseq
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp1_good' (by decide) (ihs n hn σ) (fun _ h => h.forceSeq hn (by omega)) fun A ⟨g, dS, hA, hf⟩ => ?_
    rw [strict_one _ (by decide) (by decide) (by decide)]
    rw [dS, D.get_mk] at hm
    have hA' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) A g.1 g.2 := hA
    have hd : den δ' (.op "Len" [s]) = ⟨.atom, .int (m : Int)⟩ := by
      rw [(den_seq1 _ _).1]; simp only [dS, D.op1, Den.lenN_eq hm]
    have go : Good (do pure (Val.int (← Ctx.seqArg A).length)) (Holds χ w j k δ' .atom (.op "Len" [s])) :=
      (hA'.seqArg_good hf hm).bind fun l ⟨hl, _⟩ => Good.pure ⟨_, hd, rfl, by rw [hl]⟩
    rcases hA'.2 with ⟨g', rfl, -⟩ | ⟨S, x, e, ρ, σ', rfl, -⟩ <;> exact go
  | @head _ _ ρ' δ' s κ hl _ hseq ihs =>
    fragcase
    obtain ⟨m, hm⟩ := hseq
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp1_good (by decide) (ihs n hn σ) (fun _ h => h.force hn (by omega)) fun A ⟨g, dS, hA⟩ => ?_
    rw [strict_one _ (by decide) (by decide) (by decide)]
    rw [dS, D.get_mk] at hm
    have hA' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) A g.1 g.2 := hA
    simp only [Ctx.strict1]
    exact (hA'.app hn (by omega) ((hm _).2 (mem_keys.2 ⟨0, by omega, rfl⟩))).imp fun R hR =>
      ⟨_, by rw [(den_seq1 _ _).2.1]; simp only [dS, D.op1]; rfl, hR⟩
  | @tail _ _ ρ' δ' s κ hl _ hseq ihs =>
    fragcase
    obtain ⟨m, hm⟩ := hseq
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp1_good' (by decide) (ihs n hn σ) (fun _ h => h.forceSeq hn (by omega)) fun A ⟨g, dS, hA, hf⟩ => ?_
    rw [strict_one _ (by decide) (by decide) (by decide)]
    rw [dS, D.get_mk] at hm
    have hA' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) A g.1 g.2 := hA
    simp only [Ctx.strict1]
    refine (hA'.seqArg_good hf hm).bind fun l ⟨hl, hv⟩ => ?_
    match l, hl, hv with
    | x :: rest, hl, hv =>
      have hr : rest.length = m := by simpa using hl
      refine Good.pure ⟨_, by rw [(den_seq1 _ _).2.2]; simp only [dS, D.op1]; rfl, fits_tuple (fun v => ?_) fun p hp => ?_⟩
      · simp only [Den.tail, Den.lenN_eq hm, Nat.add_sub_cancel, hr]
      · rw [keys_one_add] at hv
        exact hv _ (.tail _ (mem_zip_map_left (hr ▸ hp)))
  | @append _ _ ρ' δ' s e κ hl _ _ hseq ihs ihe =>
    fragcase
    obtain ⟨m, hm⟩ := hseq
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp2_good' (by decide) (ihs n hn σ) (ihe n hn σ) (fun _ h => h.forceSeq hn (by omega))
      (fun _ h => h.force hn (by omega)) fun A B ⟨g, dS, hA, hf⟩ hB => ?_
    rw [strict_two _ (by decide) (by decide) (by decide)]
    rw [dS, D.get_mk] at hm
    have hA' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) A g.1 g.2 := hA
    simp only [Ctx.strict2]
    refine (hA'.seqArg_good hf hm).bind fun l ⟨hl, hv⟩ => ?_
    refine Good.pure ⟨_, by rw [(den_seq2 _ _ _).1]; simp only [dS, D.op2]; rfl, fits_tuple (fun v => ?_) fun p hp => ?_⟩
    · simp only [Den.append, Den.lenN_eq hm, List.length_append, List.length_singleton, hl]
    · rw [List.length_append, List.length_singleton, hl, keys_succ, List.zip_append (by simp [keys, hl])] at hp
      dsimp only [Den.append]
      rw [Den.lenN_eq hm]
      rcases List.mem_append.1 hp with hp | hp
      · simp only [keys_ne_succ (List.of_mem_zip hp).1, ite_false]; exact hv _ hp
      · rw [List.mem_singleton.1 hp]; simp only [ite_true]; exact hB.get
  | @concat _ _ ρ' δ' s t κ hl _ _ hseq hseq' ihs iht =>
    fragcase
    obtain ⟨m, hm⟩ := hseq
    obtain ⟨m', hm'⟩ := hseq'
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp2_good' (by decide) (ihs n hn σ) (iht n hn σ) (fun _ h => h.forceSeq hn (by omega))
      (fun _ h => h.forceSeq hn (by omega)) fun A B ⟨g, dS, hA, hf⟩ ⟨g', dT, hB, hf'⟩ => ?_
    rw [strict_two _ (by decide) (by decide) (by decide)]
    rw [dS, D.get_mk] at hm
    rw [dT, D.get_mk] at hm'
    have hA' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) A g.1 g.2 := hA
    have hB' : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) B g'.1 g'.2 := hB
    have go : Good (do pure (Ref.tuple ((← Ctx.seqArg A) ++ (← Ctx.seqArg B)))) (Holds χ w j k δ' (.fcn κ) (.op "\\o" [s, t])) := by
      refine (hA'.seqArg_good hf hm).bind fun l ⟨hl, hv⟩ => (hB'.seqArg_good hf' hm').bind fun l' ⟨hl', hv'⟩ => ?_
      refine Good.pure ⟨_, by rw [(den_seq2 _ _ _).2]; simp only [dS, dT, D.op2, D.get_mk]; rfl, fits_tuple (fun v => ?_) fun p hp => ?_⟩
      · simp only [Den.concat, Den.lenN_eq hm, Den.lenN_eq hm', List.length_append, hl, hl']
      · rw [List.length_append, hl, hl', keys_add, List.zip_append (by simp [keys, hl])] at hp
        dsimp only [Den.concat]
        rw [Den.lenN_eq hm]
        rcases List.mem_append.1 hp with hp | hp
        · simp only [(List.of_mem_zip hp).1, ite_true]; exact hv _ hp
        · rw [List.zip_map_left] at hp
          obtain ⟨⟨v, u⟩, hvu, rfl⟩ := List.mem_map.1 hp
          have hvk := (List.of_mem_zip hvu).1
          simp only [Prod.map, id]
          simp only [shift_keys hvk, ite_false, shift_back hvk]; exact hv' _ hvu
    rcases hA'.2 with ⟨g1, rfl, -⟩ | ⟨S, x, e, ρ, σ', rfl, -⟩ <;> simp only [Ctx.strict2] <;> exact go
  | @memSeq _ _ ρ' δ' f s κ hl hs _ _ ihf ihs =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    -- `Seq(s)`'s value, as `s`'s says
    have hseq : ∀ i ≤ k, Good (sem (.classical χ) w i σ ρ' (.op "Seq" [s]))
        fun R => ∃ S, den δ' s = ⟨.set κ, S⟩ ∧ SeqVal χ w j k κ S R := fun i hi => by
      cases i with
      | zero => exact Good.unknown
      | succ i =>
        show Good (Val.canon <$> (tie _ w i).op σ ρ' "Seq" [s]) _
        rw [op_strict _ (hs.lookup i) (by simp [special])]
        refine Good.map (Φ := fun R => ∃ S, den δ' s = ⟨.set κ, S⟩ ∧ SeqVal χ w j k κ S R) ?_
          fun _ ⟨S, dS, h⟩ => ⟨S, dS, h.canon⟩
        exact strictOp1_good (by decide) (ihs i (by omega) σ) (fun _ h => h.force (by omega) (by omega))
          fun B ⟨S, dS, hB⟩ => by
            rw [strict_one _ (by decide) (by decide) (by decide)]
            exact (Fits.seq_good i hB).imp fun R h => ⟨S, dS, h⟩
    exact strictOp2_good (by decide) (ihf n hn σ) (hseq n hn) (fun _ h => h.force hn (by omega))
      (fun R ⟨S, dS, hR⟩ => by
        rcases hR with hR | ⟨B, hB, rfl⟩
        · exact (hR.force hn (by omega)).imp fun _ h => ⟨S, dS, .inl h⟩
        · exact Good.pure ⟨S, dS, .inr ⟨B, hB, rfl⟩⟩) fun F R ⟨g, dF, hF⟩ ⟨S, dS, hR⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (SeqVal.mem_good n hn hkj hF hR).map fun c hc => holds_bool (by
          simp only [den]; generalize den δ' f = X at dF; subst dF
          simp only [dS, D.get_mk]) hc
  | @memProduct _ _ ρ' δ' f ts κ hl hx hk _ _ ihf ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    let Ts := D.tableG (.set κ) ((keys ts.length).zip (dens δ' ts))
    have hdn : ((keys ts.length).zip (dens δ' ts)).map Prod.fst = keys ts.length :=
      List.map_fst_zip (by simp [keys, dens_eq])
    -- the product's value, as its factors' sets say
    have hps : ∀ i ≤ k, Good (sem (.classical χ) w i σ ρ' (.op "\\X" ts))
        fun R => ∃ fs : List Val, fs.length = ts.length ∧
          (∀ p ∈ (keys fs.length).zip fs, Fits χ w j k (.set κ) (Ts p.1) p.2) ∧ ProdVal χ w j k κ fs Ts R := fun i hi => by
      cases i with
      | zero => exact Good.unknown
      | succ i =>
        show Good (Val.canon <$> (tie _ w i).op σ ρ' "\\X" ts) _
        rw [op_strict _ (hx.lookup i) (by simp [special])]
        refine Good.map (Φ := fun R => ∃ fs : List Val, fs.length = ts.length ∧
          (∀ p ∈ (keys fs.length).zip fs, Fits χ w j k (.set κ) (Ts p.1) p.2) ∧ ProdVal χ w j k κ fs Ts R) ?_
          fun _ ⟨fs, h1, h2, h3⟩ => ⟨fs, h1, h2, h3.canon⟩
        refine strictOp_good (by decide) (fun t ht => ih t ht i (by omega) σ) (fun _ _ h => h.force (by omega) (by omega)) fun vs hz => ?_
        show Good (Ctx.product vs) _
        have h2 : ∀ p ∈ (keys vs.length).zip vs, Fits χ w j k (.set κ) (Ts p.1) p.2 := fun p hp => by
          obtain ⟨t, h1, h2⟩ := mem_zip3 (l₂ := ts) (by simp [keys, hz.1]) hz.1 hp
          obtain ⟨y, dy, hy⟩ := hz.2 (t, p.2) h2
          have : Ts p.1 = y := D.tableG_eq (by rw [hdn]; exact keys_nodup _) (by
            rw [dens_eq, List.zip_map_right]
            exact List.mem_map.2 ⟨_, by rw [hz.1] at h1; exact h1, by simp [dy]⟩)
          rw [this]; exact hy
        exact (Fits.product_good h2).imp fun R h => ⟨vs, hz.1, h2, h⟩
    exact strictOp2_good (by decide) (ihf n hn σ) (hps n hn) (fun _ h => h.force hn (by omega))
      (fun R ⟨fs, h1, h2, hR⟩ => by
        rcases hR with hR | rfl
        · exact (hR.force hn (by omega)).imp fun _ h => ⟨fs, h1, h2, .inl h⟩
        · exact Good.pure ⟨fs, h1, h2, .inr rfl⟩) fun F R ⟨g, dF, hF⟩ ⟨fs, h1, h2, hR⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (ProdVal.mem_good n hn hkj h2 hF hR).map fun c hc => holds_bool (by
          simp only [den]; generalize den δ' f = X at dF; subst dF
          rw [hk]; simp only [Kind.elem, D.get_mk, h1]; rfl) hc
  | @memRecordSet _ _ ρ' δ' f fields κ hl hnd hk _ _ ihf ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    let Ts := D.tableG (.set κ) (denFields δ' fields)
    -- the record set's value, as its fields' sets say
    have hrs : ∀ i ≤ k, Good (sem (.classical χ) w i σ ρ' (.recordSet fields))
        fun R => ∃ fs : List (String × Val), fs.map Prod.fst = fields.map Prod.fst ∧
          (∀ p ∈ fs, Fits χ w j k (.set κ) (Ts (.str p.1)) p.2) ∧ RecVal χ w j k κ fs Ts R := fun i hi => by
      cases i with
      | zero => exact Good.unknown
      | succ i =>
        show Good (Val.canon <$> (tie _ w i).eval σ ρ' (.recordSet fields)) _
        refine Good.map (Φ := fun R => ∃ fs : List (String × Val), fs.map Prod.fst = fields.map Prod.fst ∧
          (∀ p ∈ fs, Fits χ w j k (.set κ) (Ts (.str p.1)) p.2) ∧ RecVal χ w j k κ fs Ts R) ?_
          fun _ ⟨fs, h1, h2, h3⟩ => ⟨fs, h1, h2, h3.canon⟩
        simp only [Ctx.eval]
        refine (mapM_good (Φ := fun fe p => p.1 = fe.1 ∧ Holds χ w j k δ' (.set κ) fe.2 p.2)
          fun fe hfe => ?_).bind fun fs hz => ?_
        · exact (ih fe hfe i (by omega) σ).bind fun R hR => Good.pure ⟨rfl, hR⟩
        have h1 : fs.map Prod.fst = fields.map Prod.fst := hz.map fun _ _ h => h.1
        have h2 : ∀ p ∈ fs, Fits χ w j k (.set κ) (Ts (.str p.1)) p.2 := fun p hp => by
          obtain ⟨fe, hfe, e1, y, dy, hy⟩ := hz.right p hp
          have : Ts (.str p.1) = y := D.tableG_eq (by rw [denFields_eq, List.map_map]; exact strKeys_nodup hnd)
            (by rw [denFields_eq, e1, ← dy]; exact List.mem_map.2 ⟨fe, hfe, rfl⟩)
          rw [this]; exact hy
        exact (Fits.recordSet_good (h1 ▸ hnd) h2).imp fun R h => ⟨fs, h1, h2, h⟩
    exact strictOp2_good (by decide) (ihf n hn σ) (hrs n hn) (fun _ h => h.force hn (by omega))
      (fun R ⟨fs, h1, h2, hR⟩ => by
        rcases hR with hR | rfl
        · exact (hR.force hn (by omega)).imp fun _ h => ⟨fs, h1, h2, .inl h⟩
        · exact Good.pure ⟨fs, h1, h2, .inr rfl⟩) fun F R ⟨g, dF, hF⟩ ⟨fs, h1, h2, hR⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2]
        have hkeys : (fs.map fun p => Val.str p.1) = fields.map fun p => Val.str p.1 := by
          rw [show (fs.map fun p => Val.str p.1) = (fs.map Prod.fst).map Val.str by simp, h1]; simp
        exact (RecVal.mem_good n hn hkj h2 hF hR).map fun c hc => holds_bool (by
          simp only [den]; generalize den δ' f = X at dF; subst dF
          rw [hk]; simp only [Kind.elem, D.get_mk, hkeys]; rfl) hc
  | @memFunSet _ _ ρ' δ' f s t κ hl hs _ _ _ ihf ihs iht =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    -- `[s -> t]`'s value, as `s`'s and `t`'s say
    have hfs : ∀ i ≤ k, Good (sem (.classical χ) w i σ ρ' (.op "->" [s, t]))
        fun R => ∃ S T, den δ' s = ⟨.set .atom, S⟩ ∧ den δ' t = ⟨.set κ, T⟩ ∧ FunVal χ w j k κ S T R := fun i hi => by
      cases i with
      | zero => exact Good.unknown
      | succ i =>
        show Good (Val.canon <$> (tie _ w i).op σ ρ' "->" [s, t]) _
        rw [op_strict _ (hs.lookup i) (by simp [special])]
        refine Good.map (Φ := fun R => ∃ S T, den δ' s = ⟨.set .atom, S⟩ ∧ den δ' t = ⟨.set κ, T⟩ ∧
          FunVal χ w j k κ S T R) ?_ fun _ ⟨S, T, dS, dT, h⟩ => ⟨S, T, dS, dT, h.canon⟩
        exact strictOp2_good (by decide) (ihs i (by omega) σ) (iht i (by omega) σ)
          (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
          fun A B ⟨S, dS, hA⟩ ⟨T, dT, hB⟩ => by
            rw [strict_two _ (by decide) (by decide) (by decide)]
            simp only [Ctx.strict2]
            exact (Fits.funSet_good i (by omega) hkj hA hB).imp fun R h => ⟨S, T, dS, dT, h⟩
    exact strictOp2_good (by decide) (ihf n hn σ) (hfs n hn) (fun _ h => h.force hn (by omega))
      (fun R ⟨S, T, dS, dT, hR⟩ => by
        rcases hR with hR | ⟨A, B, hA, hB, rfl⟩
        · exact (hR.force hn (by omega)).imp fun _ h => ⟨S, T, dS, dT, .inl h⟩
        · exact Good.pure ⟨S, T, dS, dT, .inr ⟨A, B, hA, hB, rfl⟩⟩) fun F R ⟨g, dF, hF⟩ ⟨S, T, dS, dT, hR⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (FunVal.mem_good n hn hkj hF hR).map fun c hc => holds_bool (by
          simp only [den]; generalize den δ' f = X at dF; subst dF
          simp only [dS, dT, D.get_mk]) hc
  | @memSubset _ _ ρ' δ' a s κ hl hs _ _ iha ihs =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    -- `SUBSET s`'s value, as `s`'s says
    have hsub : ∀ i ≤ k, Good (sem (.classical χ) w i σ ρ' (.op "SUBSET" [s]))
        fun R => ∃ S, den δ' s = ⟨.set κ, S⟩ ∧ SubsetVal χ w j k κ S R := fun i hi => by
      cases i with
      | zero => exact Good.unknown
      | succ i =>
        show Good (Val.canon <$> (tie _ w i).op σ ρ' "SUBSET" [s]) _
        rw [op_strict _ (hs.lookup i) (by simp [special])]
        refine Good.map (Φ := fun R => ∃ S, den δ' s = ⟨.set κ, S⟩ ∧ SubsetVal χ w j k κ S R) ?_
          fun _ ⟨S, dS, h⟩ => ⟨S, dS, h.canon⟩
        exact strictOp1_good (by decide) (ihs i (by omega) σ) (fun _ h => h.force (by omega) (by omega))
          fun Sv ⟨S, dS, hS⟩ => by
            rw [strict_one _ (by decide) (by decide) (by decide)]
            exact (Fits.subset_good i hS).imp fun R h => ⟨S, dS, h⟩
    exact strictOp2_good (by decide) (iha n hn σ) (hsub n hn) (fun _ h => h.force hn (by omega))
      (fun R ⟨S, dS, hR⟩ => by
        rcases hR with hR | ⟨Sv, hS, rfl⟩
        · exact (hR.force hn (by omega)).imp fun _ h => ⟨S, dS, .inl h⟩
        · exact Good.pure ⟨S, dS, .inr ⟨Sv, hS, rfl⟩⟩) fun A B ⟨T, dA, hA⟩ ⟨S, dS, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (SubsetVal.mem_good n hn hkj hA hB).map fun c hc => holds_bool (by
          simp only [den]; generalize den δ' a = X at dA; subst dA
          simp only [dS, D.get_mk]; rfl) hc
  | @union _ _ ρ' δ' s κ hl _ ihs =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (ihs n hn σ) (fun _ h => h.force hn (by omega)) fun A ⟨S, dS, hA⟩ => by
      rw [strict_one _ (by decide) (by decide) (by decide)]
      exact (Fits.union_good n hn hkj hA).imp fun R hR => ⟨_, by simp only [den, dS], hR⟩
  | @card _ _ ρ' δ' s κ hl _ hfin ihs =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (ihs n hn σ) (fun _ h => h.force hn (by omega)) fun A ⟨P, dP, hA⟩ => by
      rw [strict_one _ (by decide) (by decide) (by decide)]
      rw [D.get_of dP] at hfin
      exact (Fits.card_good n hn hkj hA hfin).imp fun R ⟨m, e, hm⟩ =>
        ⟨.int m, by simp only [den, dP, Den.card_eq hm], by subst e; exact ⟨rfl, rfl⟩⟩
  | @case _ _ ρ' δ' arms o κ hg ha hoth hnone heqv ihg iha iho =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    simp only [Ctx.eval]
    refine (mapM_good (Φ := fun pa b => b = true ↔ (den δ' pa.1).holds) fun pa hpa => ?_).bind fun gs hz => ?_
    · obtain ⟨p, a⟩ := pa
      exact soft_good (asBool_good (ihg _ hpa n hn σ))
    obtain ⟨T1, T2, T3⟩ := taken_spec arms gs hz
    have hden : ∀ e es, ((arms.zip gs).filter (·.2)).map (·.1.2) = e :: es → den δ' (.case arms o) = den δ' e :=
      fun e es h => by cases o <;> simp only [den] <;> exact T2 e es h _
    have harm : ∀ e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), ∀ n ≤ k, ∀ σ,
        Good (sem (.classical χ) w n σ ρ' e) (Holds χ w j k δ' κ e) := fun e he => by
      obtain ⟨pa, hpa, hp, rfl⟩ := T3 e he
      exact iha pa hpa hp
    split
    · rename_i e h
      have hno := T1 h
      exact (iho e rfl hno n hn σ).imp fun R hR =>
        (Holds.congr (by simp only [den]; exact denArms_none hno)).2 hR
    · rename_i h
      obtain ⟨pa, hpa, hp⟩ := hnone rfl
      exact absurd hp (T1 h pa hpa)
    · rename_i e h
      exact (harm e (by rw [h]; exact .head _) n hn σ).imp fun R hR => (Holds.congr (hden e [] h)).2 hR
    · rename_i e es _ h
      refine (harm e (by rw [h]; exact .head _) n hn σ).bind fun v hv => ?_
      refine (mapM_good (Φ := fun e v => Holds χ w j k δ' κ e v) fun u hu =>
        harm u (by rw [h]; exact .tail _ hu) n hn σ).bind fun vs hvs => ?_
      refine (allOf_known fun r hr => ?_).bind fun b _ => ?_
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
        obtain ⟨e', -, hu'⟩ := hvs.right u hu
        obtain ⟨d, dA, hA⟩ := hv
        obtain ⟨d', dB, hB⟩ := hu'
        exact (Fits.eq_good n hn (by omega) d d' v u hA hB).imp fun _ _ => trivial
      · cases b
        · exact Good.unknown
        · exact Good.pure ((Holds.congr (hden e es h)).2 hv)
  | @fcn _ _ ρ' δ' x s e κ _ hk hbody ihs ihe =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .fcn x S e) _
    refine (set_arg_good (ihs n hn σ)).bind fun S ⟨⟨P, dP, hS⟩, hc⟩ => ?_
    have hP : (den δ' s).get (.set .atom) = P := D.get_of dP
    rw [hP] at hbody ihe
    have dF : den δ' (.bind .fcn x s e) = ⟨.fcn κ, ((P, fun v => (den (δ'.bind x ⟨.atom, v⟩) e).get κ) :
        (Val → Prop) × (Val → Den κ))⟩ := by rw [den_fcn hk, hP]
    have body : ∀ v, P v → ∀ ρ'', (∀ y, y ≠ "$self" → ρ''.lookup y = ((x, .val v) :: ρ').lookup y) →
        ∀ i ≤ k, ∀ σ', Good (sem (.classical χ) w i σ' ρ'' e)
          (Fits χ w j k κ ((den (δ'.bind x ⟨.atom, v⟩) e).get κ)) :=
      fun v hv ρ'' hρ i hi σ' => (ihe v hv ρ'' hρ i hi σ').imp fun _ h => h.get
    -- Below `j - 1`, one level down.
    have deep : ∀ v, P v → ∀ ρ'', (∀ y, y ≠ "$self" → ρ''.lookup y = ((x, .val v) :: ρ').lookup y) →
        ∀ i < j - 1, ∀ σ', Good (sem (.classical χ) w i σ' ρ'' e)
          (Fits χ w (j - 1) (j - 1) κ ((den (δ'.bind x ⟨.atom, v⟩) e).get κ)) :=
      fun v hv ρ'' hρ i hi σ' => (ihj (j - 1) (by omega) (j - 1) (Nat.le_refl _)
        ((hbody v hv ρ'' hρ).mono (Below.down j k (by omega))) i (by omega) σ').imp fun _ h => h.get
    have self : ∀ (a F : Val) y, y ≠ "$self" →
        List.lookup y ((x, .val a) :: ("$self", .val F) :: ρ') = ((x, .val a) :: ρ').lookup y := by
      intro a F y hy
      simp only [List.lookup]
      split
      · rfl
      · have : (y == "$self") = false := by simpa using hy
        simp [this]
    unfold Ctx.binder
    simp only
    split
    · rename_i l _
      have hl := hS.2.2.2.1 l rfl
      have ha : ∀ u ∈ l, u.atom := fun u hu => hS.2.2.1 u ((hl u).1 hu)
      refine (mapM_pairs (Φ := fun v R => Fits χ w j k κ ((den (δ'.bind x ⟨.atom, v⟩) e).get κ) R)
        fun v hv => soft_good (body v ((hl v).1 hv) _ (fun _ _ => rfl) n hn σ)).bind fun g ⟨eg, hg⟩ => ?_
      refine (mkFcn_good n (fun p hp => ha _ (eg ▸ List.mem_map_of_mem hp))
        (eg ▸ nodup_atoms hc ha)).imp fun R e' => ⟨_, dF, ?_⟩
      subst e'
      refine ⟨hS.2.2.1, .inl ⟨g, rfl, fun v u hvu => ?_, fun v hv => ?_, eg ▸ nodup_atoms hc ha⟩⟩
      · have hv : v ∈ l := eg ▸ List.mem_map_of_mem (f := Prod.fst) hvu
        exact ⟨(hl v).1 hv, hg _ hvu⟩
      · obtain ⟨p, hp, e''⟩ := List.mem_map.1 (show v ∈ g.map Prod.fst from eg ▸ (hl v).2 hv)
        exact ⟨p.2, e'' ▸ hp⟩
    · split
      · exact Good.unknown
      · simp only [hS.isSet, ite_true]
        exact Good.whole <| Good.pure ⟨_, dF, hS.2.2.1, .inr ⟨_, x, e, ρ', σ, rfl, hS, nofun,
          fun i hi a ha => body a ha _ (self a _) i (by omega) σ,
          fun i hi a ha => deep a ha _ (self a _) i hi σ⟩⟩
    · rename_i hne _
      simp only [hS.isSet, ite_true]
      exact Good.whole <| Good.pure ⟨_, dF, hS.2.2.1, .inr ⟨S, x, e, ρ', σ, rfl, hS, fun l h => absurd h (hne l),
        fun i hi a ha => body a ha _ (self a _) i (by omega) σ,
        fun i hi a ha => deep a ha _ (self a _) i hi σ⟩⟩
  | @app _ _ ρ' δ' f a κ hl _ _ hd ihf iha =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictApp_good (ihf n (by omega) σ) (iha n (by omega) σ) fun F A ⟨g, dF, hF⟩ ⟨a', dA, _, hA⟩ => by
      rw [hA] at dA
      obtain ⟨u, du, hu⟩ := hd
      rw [dA] at du
      obtain rfl := D.mk_inj du
      have hF : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) F g.1 g.2 := hF
      have hP : g.1 A := by rw [D.get_of dF] at hu; exact hu
      exact (hF.app (by omega) (by omega) hP).imp fun R hR => ⟨_, by simp [den, dF, dA], hR⟩
  | @domain _ _ ρ' δ' f κ hl _ ihf =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (ihf n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) fun F ⟨g, dF, hF⟩ => by
      rw [strict_one _ (by decide) (by decide) (by decide)]
      have hF : Fcn χ w j k (Fits χ w j k κ) (Fits χ w (j - 1) (j - 1) κ) F g.1 g.2 := hF
      exact hF.domain.imp fun R hR => ⟨g.1, by simp [den, dF], hR⟩
  | @tuple _ _ ρ' δ' ts κ hl hk _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp_good (by decide) (fun t ht => ih t ht n (by omega) σ) (fun _ _ h => h.force (by omega) (by omega)) fun vs hz => ?_
    show Good (pure (Ref.tuple vs)) _
    have hlen : (dens δ' ts).length = ts.length := by simp [dens_eq]
    refine Good.pure ⟨_, den_tuple hk, ?_⟩
    rw [tuple_keys, hz.1]
    refine fcn_table (by rw [List.map_fst_zip (by simp [keys, hz.1])]; exact keys_nodup _) ?_ (fun p hp => keys_atom (List.of_mem_zip hp).1) (fun k u hku => ?_) fun p hp => ?_
    · rw [List.map_fst_zip (by simp [hlen, keys])]; exact keys_nodup _
    · obtain ⟨t, h1, h2⟩ := mem_zip3 (l₂ := ts) (by simp [keys]) hz.1 hku
      obtain ⟨y, dy, hy⟩ := hz.2 (t, u) h2
      refine ⟨y, ?_, hy⟩
      rw [dens_eq, List.zip_map_right]
      exact List.mem_map.2 ⟨_, h1, by simp [dy]⟩
    · exact mem_zip_left (by simp [hz.1, keys]) (List.of_mem_zip hp).1
  | @record _ _ ρ' δ' fields κ hn hk _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    simp only [Ctx.eval]
    refine (mapM_good (Φ := fun fe p => p.1 = .str fe.1 ∧ Holds χ w j k δ' κ fe.2 p.2)
      fun fe hfe => ?_).bind fun g hz => ?_
    · exact (soft_good (ih fe hfe n (by omega) σ)).bind fun R hR => Good.pure ⟨rfl, hR⟩
    have hkeys : (fields.map fun fe => Val.str fe.1).Nodup := by
      rw [show (fields.map fun fe => Val.str fe.1) = (fields.map Prod.fst).map Val.str by simp]
      exact nodup_map (fun a b e => by cases e; rfl) hn
    refine (mkFcn_good n (fun p hp => ?_) (by rw [hz.map fun _ _ h => h.1]; exact hkeys)).imp
      fun R e' => ⟨_, den_record hk, ?_⟩
    · obtain ⟨fe, -, h1, -⟩ := hz.right p hp; rw [h1]; rfl
    subst e'
    rw [denFields_eq]
    refine fcn_table (by rw [hz.map fun _ _ h => h.1]; exact hkeys) (by rw [List.map_map]; exact hkeys) (fun p hp => ?_) (fun k u hku => ?_) fun p hp => ?_
    · obtain ⟨fe, -, rfl⟩ := List.mem_map.1 hp; rfl
    · obtain ⟨fe, hfe, h1, y, dy, hy⟩ := hz.right _ hku
      simp only at h1
      exact ⟨y, List.mem_map.2 ⟨fe, hfe, by rw [h1, dy]⟩, hy⟩
    · obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hp
      obtain ⟨⟨k, u⟩, hb, h1, -⟩ := hz.left fe hfe
      simp only at h1
      exact ⟨u, h1 ▸ hb⟩
  | @except _ _ ρ' δ' f us κ _ _ hd _ ihf ihk ihe =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    simp only [Ctx.eval]
    -- The updates one by one, each as `den` gives it.
    have fold : ∀ vs : List (List Expr × Expr), (∀ u ∈ vs, u ∈ us) → ∀ x F, FitsD χ w j k (.fcn κ) x F →
        Good (vs.foldlM (fun v (u : List Expr × Expr) => do
            (tie (.classical χ) w n).update σ ρ' v (← u.1.mapM ((tie (.classical χ) w n).ev σ ρ')) u.2) F)
          (FitsD χ w j k (.fcn κ) (denUpdates δ' x vs)) := by
      intro vs
      induction vs with
      | nil => exact fun _ x F hF => Good.pure hF
      | cons u vs ih =>
        intro hsub x F ⟨d, dx, hF⟩
        subst dx
        have hu := hsub u (.head _)
        simp only [List.foldlM_cons, denUpdates]
        refine ((mapM_good (Φ := fun t K => Holds χ w j k δ' .atom t K)
          fun t ht => ihk u hu t ht n hn σ).bind fun ks hz => ?_).bind
          fun F' hF' => ih (fun u hu => hsub u (.tail _ hu)) _ F' hF'
        rw [dens_eq, ← hz.map fun _ _ ⟨_, dy, _, e⟩ => by rw [dy, e]]
        exact update_good hn (fun k hk => let ⟨_, _, _, _, h, _⟩ := hz.right k hk; h) (hz.1 ▸ hd u hu)
          (by rw [hz.1]) (fun v d' h => ihe u hu j k (Below.refl j k) v d' h rfl rfl n hn σ) hF
    exact ((ihf n hn σ).bind fun F hF => Holds.force hn (by omega) hF).bind fun F hF => fold us (fun _ h => h) _ F hF
  | @filter _ _ ρ' δ' x s p κ _ hp ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .filter x S p) _
    refine (set_arg_good (ihs n hn σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    rw [D.get_of dP] at hp ihp
    have dF : den δ' (.bind .filter x s p) =
        ⟨.set κ, fun y => Den.mem κ P y ∧ (den (δ'.bind x ⟨κ, y⟩) p).holds⟩ := by simp only [den, dP]
    have test : ∀ u y, Fits χ w j k κ y u → Den.mem κ P y →
        Good ((tie (.classical χ) w n).ev σ ((x, .val u) :: ρ') p >>= asBool)
          (· = true ↔ (den (δ'.bind x ⟨κ, y⟩) p).holds) := fun u y hF hy =>
      asBool_good (ihp j k (Below.refl j k) y u hy hF rfl rfl n hn σ)
    rcases hS.cases_set with ⟨l, rfl⟩ | ⟨rfl, s', rfl⟩
    · unfold Ctx.binder
      simp only
      exact (elems_filter n (Fits.eq_good n hn (by omega)) (fun h e => Fits.congr (Den.eqv_symm e) h)
        (Fits.elems hS) fun u y hF hy => soft_good (test u y hF hy)).imp fun R ⟨z, e, hz⟩ => ⟨_, dF, e ▸ Fits.of_elems' hz⟩
    · unfold Ctx.binder
      simp only [hS.isSet, ite_true]
      -- Membership below `j`, one level down.
      exact Good.whole <| Good.pure ⟨_, dF, atoms_filter hS fun v hv i hi => asBool_good
        (ihj (j - 1) (by omega) (j - 1) (Nat.le_refl _)
          (hp (j - 1) (j - 1) (Below.down j k (by omega)) v v hv ⟨hS.2.2.1 v hv, rfl⟩) i (by omega) σ)⟩
  | @map _ _ ρ' δ' x s e κ κ' _ hk hb ihs ihe =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .map x S e) _
    refine (set_arg_good (ihs n hn σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    rw [D.get_of dP] at hb ihe
    have dM := den_map dP hk
    rcases hS.cases_set with ⟨l, rfl⟩ | ⟨rfl, s', rfl⟩
    · have hl := Fits.elems hS
      unfold Ctx.binder
      simp only [asSet, pure_bind]
      refine (mapM_good (Φ := fun u R => ∀ y, Den.mem κ P y ∧ Fits χ w j k κ y u →
          Holds χ w j k (δ'.bind x ⟨κ, y⟩) κ' e R) fun u hu => ?_).bind fun vs hz => ?_
      · obtain ⟨y0, hy0, hF0⟩ := hl.1 u hu
        exact soft_good (Good.forall ⟨y0, hy0, hF0⟩ fun y ⟨hy, hF⟩ => ihe j k (Below.refl j k) y u hy hF rfl rfl n hn σ)
      refine (fits_mkSet n hn hkj (κ := κ')
        (Q := fun z => ∃ y, Den.mem κ P y ∧ den (δ'.bind x ⟨κ, y⟩) e = ⟨κ', z⟩)
        ⟨fun R hR => ?_, fun z ⟨y, hy, d⟩ => ?_⟩).imp fun R hR => ⟨_, dM, hR⟩
      · obtain ⟨u, hu, h⟩ := hz.right R hR
        obtain ⟨y, hy, hF⟩ := hl.1 u hu
        obtain ⟨z, dz, hz'⟩ := h y ⟨hy, hF⟩
        exact ⟨z, ⟨y, hy, dz⟩, hz'⟩
      · obtain ⟨u, hu, hF⟩ := hl.2 y hy
        obtain ⟨R, hR, h⟩ := hz.left u hu
        obtain ⟨z', dz', hz'⟩ := h y ⟨hy, hF⟩
        rw [d] at dz'
        obtain rfl := D.mk_inj dz'
        exact ⟨R, hR, hz'⟩
    · unfold Ctx.binder
      simp only [asSet, hS.2.1 _ rfl, Bool.false_eq_true, ite_false]
      exact Good.unknown
  | @all _ _ ρ' δ' x s p κ hs0 hp ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    simp only [Ctx.eval, hs0.unbind_none n .all x p]
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .all x S p) _
    refine (set_arg_good (ihs n hn σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    rw [D.get_of dP] at hp ihp
    have dA : den δ' (.bind .all x s p) =
        ⟨.bool, ∀ y, Den.mem κ P y → (den (δ'.bind x ⟨κ, y⟩) p).holds⟩ := by simp only [den, dP]
    have test : ∀ u y, Fits χ w j k κ y u → Den.mem κ P y →
        Good ((tie (.classical χ) w n).ev σ ((x, .val u) :: ρ') p >>= asBool)
          (· = true ↔ (den (δ'.bind x ⟨κ, y⟩) p).holds) := fun u y hF hy =>
      asBool_good (ihp j k (Below.refl j k) y u hy hF rfl rfl n hn σ)
    unfold Ctx.binder
    simp only
    rcases hS.cases_set with ⟨l, rfl⟩ | ⟨rfl, s', rfl⟩
    · exact (boolean_good (elems_allOf (Fits.elems hS) test)).map fun b hb => holds_bool dA hb
    · exact (boolean_good (all_good n (by omega) hS fun v hv => test v v ⟨hS.2.2.1 v hv, rfl⟩ hv)).map
        fun b hb => holds_bool dA hb
  | @ex _ _ ρ' δ' x s p κ hs0 hp ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    simp only [Ctx.eval, hs0.unbind_none n .ex x p]
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .ex x S p) _
    refine (set_arg_good (ihs n hn σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    rw [D.get_of dP] at hp ihp
    have dE : den δ' (.bind .ex x s p) =
        ⟨.bool, ∃ y, Den.mem κ P y ∧ (den (δ'.bind x ⟨κ, y⟩) p).holds⟩ := by simp only [den, dP]
    have neg : ∀ u y, Fits χ w j k κ y u → Den.mem κ P y →
        Good ((! ·) <$> ((tie (.classical χ) w n).ev σ ((x, .val u) :: ρ') p >>= asBool))
          (· = true ↔ ¬ (den (δ'.bind x ⟨κ, y⟩) p).holds) := fun u y hF hy =>
      (asBool_good (ihp j k (Below.refl j k) y u hy hF rfl rfl n hn σ)).map
        (Ψ := fun c => c = true ↔ ¬ (den (δ'.bind x ⟨κ, y⟩) p).holds) fun b hb => by cases b <;> simp_all
    have h : Good ((tie (.classical χ) w n).all S fun u =>
        (! ·) <$> ((tie (.classical χ) w n).ev σ ((x, .val u) :: ρ') p >>= asBool))
        (· = true ↔ ∀ y, Den.mem κ P y → ¬ (den (δ'.bind x ⟨κ, y⟩) p).holds) := by
      rcases hS.cases_set with ⟨l, rfl⟩ | ⟨rfl, s', rfl⟩
      · exact elems_all n (Fits.elems hS) neg
      · exact all_good n (by omega) hS fun v hv => neg v v ⟨hS.2.2.1 v hv, rfl⟩ hv
    unfold Ctx.binder
    simp only
    rcases hS.cases_set with ⟨l, rfl⟩ | ⟨rfl, s', rfl⟩
    · have ha := elems_anyOf (Fits.elems hS) fun u y hF hy =>
        asBool_good (ihp j k (Below.refl j k) y u hy hF rfl rfl n hn σ)
      exact (boolean_good ha).map fun b hb => holds_bool dE hb
    unfold Ctx.any
    refine (boolean_good (h.map (Ψ := fun b => b = true ↔ ∃ y, Den.mem _ P y ∧ (den (δ'.bind x ⟨_, y⟩) p).holds)
      fun b hb => ?_)).map fun b hb => holds_bool dE hb
    cases b
    · simp only [Bool.not_false, true_iff]
      exact Classical.byContradiction fun hne => by
        simp only [Bool.false_eq_true, false_iff] at hb
        exact hb fun y hy hp => hne ⟨y, hy, hp⟩
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      exact hb.1 rfl
  | @choose _ _ ρ' δ' x s p κ hχ hδ hs0 hp hex hrep ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    simp only [Ctx.eval, hs0.unbind_none n .choose x p]
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .choose x S p) _
    refine (set_arg_good (ihs n hn σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    rw [D.get_of dP] at hp ihp hex hrep
    have dC : den δ' (.bind .choose x s p) = ⟨κ, Den.ofVal κ (χ fun v =>
        ∃ y, Den.mem κ P y ∧ (den (δ'.bind x ⟨κ, y⟩) p).holds ∧ Den.Rep κ v y)⟩ := by
      simp only [den, dP, hδ]
    have test : ∀ u y, Fits χ w j k κ y u → Den.mem κ P y →
        Good ((tie (.classical χ) w n).ev σ ((x, .val u) :: ρ') p >>= asBool)
          (· = true ↔ (den (δ'.bind x ⟨κ, y⟩) p).holds) := fun u y hF hy =>
      asBool_good (ihp j k (Below.refl j k) y u hy hF rfl rfl n hn σ)
    rcases hS.cases_set with ⟨l, rfl⟩ | ⟨rfl, s', rfl⟩
    · have hl := Fits.elems hS
      unfold Ctx.binder
      simp only
      rw [tie_O]
      refine (filterM_split (Φ := fun u c => ∀ y, Fits χ w j k κ y u → Den.mem κ P y →
          (c = true ↔ (den (δ'.bind x ⟨κ, y⟩) p).holds)) fun u hu => ?_).bind fun r ⟨h1, h2⟩ => ?_
      · obtain ⟨y0, hy0, hF0⟩ := hl.1 u hu
        exact fun kn => let ⟨c, e, _⟩ := test u y0 hF0 hy0 kn; ⟨c, e, fun y hF hy => (test u y hF hy).ok e⟩
      exact (choose_elems_good hχ hl _ (fun u hu => ⟨(h1 u hu).1, fun y hF hy => ((h1 u hu).2 y hF hy).1 rfl⟩)
        (fun u hu => (h2 u hu).imp_right fun h y hF hy hR => absurd ((h y hF hy).2 hR) (by simp))
        hex hrep).imp fun R hR => ⟨_, dC, hR⟩
    · unfold Ctx.binder
      simp only [hS.isSet, ite_true]
      rw [tie_O]
      have hX : (fun v => ∃ y, Den.mem .atom P y ∧ (den (δ'.bind x ⟨.atom, y⟩) p).holds ∧ Den.Rep .atom v y) =
          fun v => P v ∧ (den (δ'.bind x ⟨.atom, v⟩) p).holds :=
        funext fun v => propext ⟨fun ⟨y, hy, h, e⟩ => by cases e; exact ⟨hy, h⟩, fun ⟨hy, h⟩ => ⟨v, hy, h, rfl⟩⟩
      have hex' : ∃ v, P v ∧ (den (δ'.bind x ⟨.atom, v⟩) p).holds := hex
      refine (choose_none_good (fun hd v => and_ok (hS.2.2.2.2 n (by omega) v)
        (fun hv => test v v ⟨hS.2.2.1 v hv, rfl⟩ hv) (hd v)) hex').imp fun R e => ⟨_, dC, ?_⟩
      rw [hX, e]
      exact ⟨hS.2.2.1 _ (hχ _ hex').1, rfl⟩
  | @ite _ _ ρ' δ' p a b κ hl _ _ _ ihp iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ ρ' "IF" [p, a, b]) _
    rw [op_if _ (hl.lookup n)]
    refine (soft_good (asBool_good (ihp n (by omega) σ))).bind fun c hc => ?_
    cases c
    · have h : ¬ (den δ' p).holds := by simpa using hc
      have e : den δ' (.op "IF" [p, a, b]) = den δ' b := by simp only [den]; exact ite_eq_right h
      exact (ihb h n (by omega) σ).imp fun R hR => (Holds.congr e).2 hR
    · have h : (den δ' p).holds := hc.1 rfl
      have e : den δ' (.op "IF" [p, a, b]) = den δ' a := by simp only [den]; exact ite_eq_left h
      exact (iha h n (by omega) σ).imp fun R hR => (Holds.congr e).2 hR
  | @recfcn _ _ ρ' δ' x s e κ _ hκ hk hG he ihs _ =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .recfcn x S e) _
    refine (set_arg_good (ihs n (by omega) σ)).bind fun S ⟨⟨P, dP, hS⟩, hc⟩ => ?_
    unfold Ctx.binder
    simp only [hS.isSet, ite_true]
    -- The function, its domain and its values as `den` gives them.
    have hP : (den δ' s).get (.set .atom) = P := D.get_of dP
    have dR := den_recfcn hk
    rw [hP] at hG he dR
    have hfix := D.fix_spec (body := fun F v =>
      (den ((δ'.bind "$self" ⟨.fcn κ, F⟩).bind x ⟨.atom, v⟩) e).get κ) hG
    have hn : ∀ l, S = .set l → l.Nodup := fun l e => by
      subst e; exact nodup_atoms hc fun u hu => hS.2.2.1 u ((hS.2.2.2.1 _ rfl u).1 hu)
    -- Kept unevaluated, and over an enumerated set forced: as claimed either way.
    suffices hF : ∀ σ, FitsD χ w j k (.fcn κ) (den δ' (.bind .recfcn x s e)) (.lazy (.fcn S x e ρ' σ)) by
      have hk := Good.whole (c := tie (.classical χ) w n) (σ := σ)
        (why := "a set or function kept unevaluated where the next state is not complete yet")
        (k := fun σ => pure (.lazy (.fcn S x e ρ' σ)))
        (Good.pure (Φ := FitsD χ w j k (.fcn κ) (den δ' (.bind .recfcn x s e))) (hF σ))
      cases S with
      | set l =>
        dsimp only; split
        · exact hk.bind fun _ h => h.force (by omega) (by omega)
        · exact (hF _).force (by omega) (by omega)
      | lazy l => cases l <;> first | exact Good.unknown | (dsimp only; split <;> first | exact hk | exact Good.unknown)
      | _ => exact Good.unknown
    -- Its body at each level and depth below, with the function as claimed there.
    intro σ
    refine ⟨_, dR, recfcn_fits (fun v hv => hS.2.2.1 v hv) hS hn
      fun j' k' hb F hF hFe i hi a ha => ?_⟩
    subst hFe
    have hb' : Below j' k' j k := by rcases hb with ⟨rfl, h⟩ | h; exact .inl ⟨rfl, by omega⟩; exact .inr h
    rw [hfix a ha]
    have hF' : FitsD χ w j' k' (.fcn κ) (den δ' (.bind .recfcn x s e)) _ := ⟨_, dR, hF⟩
    -- Its values settled: of a plain kind, or a `Table`'s.
    have st : ∀ R, sem (.classical χ) w i σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x e ρ' σ))) :: ρ') e = .ok R →
        Settled κ R := fun R hR =>
      hκ.imp id fun ⟨κ', e', hp, hT⟩ => ⟨κ', e', hp, (hT a _).fcn i σ R hR⟩
    rcases hb with ⟨hj', hk'⟩ | ⟨hj', hk'⟩
    · subst hj'
      exact ((ihk k' hk' (he j' k' hb' _ a hF' ha) i hi σ).and_ok st).imp
        fun _ h => ⟨by have := h.1; rw [dR] at this; exact this.get, h.2⟩
    · exact ((ihj j' hj' k' hk' (he j' k' hb' _ a hF' ha) i hi σ).and_ok st).imp
        fun _ h => ⟨by have := h.1; rw [dR] at this; exact this.get, h.2⟩
  | arith hl ho _ _ hv iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨v, dv⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [op_strict _ (hl.lookup n) (by simp [special])]
      exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
        fun A B ⟨_, dA, _, hA⟩ ⟨_, dB, _, hB⟩ => by
          rw [hA] at dA
          rw [hB] at dB
          rw [strict_two _ (by decide) (by decide) (by decide)]
          have dv' := dv
          simp [den, dA, dB, D.intOps] at dv'
          cases A <;> cases B <;> simp at dv'
          rw [strict2_arith _ (by decide) rfl]
          simp only [D.arith] at dv'
          first
          | exact Good.pure ⟨_, dv, rfl, by first | (subst dv'; rfl) | (simp at dv'; subst dv'; rfl)⟩
          | split <;> rename_i h <;> (try simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq, bne_iff_ne, ne_eq] at h)
            · rw [ite_eq_left (by omega)] at dv'
              exact Good.pure ⟨_, dv, rfl, by first | (subst dv'; rfl) | (simp at dv'; subst dv'; rfl)⟩
            · rw [ite_eq_right (by omega)] at dv'
              first
              | cases dv'
              | split <;> rename_i h' <;> (try simp only [Bool.or_eq_true, beq_iff_eq] at h')
                · rw [ite_eq_left (by omega)] at dv'
                  exact Good.pure ⟨_, dv, rfl, by first | (subst dv'; rfl) | (simp at dv'; subst dv'; rfl)⟩
                · rw [ite_eq_right (by omega)] at dv'
                  cases dv'
          | split
            · exact Good.unknown
            split <;> rename_i h <;> (try simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq, bne_iff_ne, ne_eq] at h)
            · rw [ite_eq_left (by omega)] at dv'
              exact Good.pure ⟨_, dv, rfl, by first | (subst dv'; rfl) | (simp at dv'; subst dv'; rfl) | (simp at dv'; subst dv'; rw [ipow_eq])⟩
            · rw [ite_eq_right (by omega)] at dv'
              first
              | cases dv'
              | split <;> rename_i h' <;> (try simp only [Bool.or_eq_true, beq_iff_eq] at h')
                · rw [ite_eq_left (by omega)] at dv'
                  exact Good.pure ⟨_, dv, rfl, by first | (subst dv'; rfl) | (simp at dv'; subst dv'; rfl) | (simp at dv'; subst dv'; rw [ipow_eq])⟩
                · rw [ite_eq_right (by omega)] at dv'
                  cases dv'
  | neg hl _ hv iha =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨v, dv⟩ := hv
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (iha n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) fun A ⟨_, dA, _, hA⟩ => by
      rw [hA] at dA
      rw [strict_one _ (by decide) (by decide) (by decide)]
      have dv' := dv
      simp [den, dA] at dv'
      cases A <;> simp at dv'
      exact Good.pure ⟨_, dv, rfl, by first | (subst dv'; rfl) | (simp at dv'; subst dv'; rfl)⟩
  | @less _ _ ρ' δ' o a b hl ho _ _ ha hb iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨i, di⟩ := ha
    obtain ⟨j, dj⟩ := hb
    have hd := den_int (o := o) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; simp only [D.intOps]; rcases ho with h | h | h | h <;> simp [h]) di dj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;>
    · rw [op_strict _ (hl.lookup n) (by simp [special])]
      exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
        fun A B ⟨_, dA, _, hA⟩ ⟨_, dB, _, hB⟩ => by
          rw [hA] at dA
          rw [hB] at dB
          rw [di] at dA
          rw [dj] at dB
          obtain rfl := D.mk_inj dA
          obtain rfl := D.mk_inj dB
          rw [strict_two _ (by decide) (by decide) (by decide)]
          exact Good.pure (holds_bool hd (by simp))
  | range hl _ _ ha hb iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨i, di⟩ := ha
    obtain ⟨j, dj⟩ := hb
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨_, dA, _, hA⟩ ⟨_, dB, _, hB⟩ => by
        rw [hA] at dA
        rw [hB] at dB
        rw [di] at dA
        rw [dj] at dB
        obtain rfl := D.mk_inj dA
        obtain rfl := D.mk_inj dB
        rw [strict_two _ (by decide) (by decide) (by decide)]
        show Good (if j - i ≥ limit then (unknown "a range too large to enumerate" : M Val)
          else pure (Val.set ((List.range (j - i + 1).toNat).map fun (k : Nat) => .int (i + k)))) _
        split
        · exact Good.unknown
        · refine Good.pure ⟨fun v => ∃ k, v = .int k ∧ i ≤ k ∧ k ≤ j,
            by rw [den_int (by simp [D.intOps]) di dj]; rfl, atoms_set ?_ fun v => ?_⟩
          · rintro _ ⟨k, rfl, -⟩; rfl
          · simp only [List.mem_map, List.mem_range]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact ⟨_, rfl, by omega, by omega⟩
            · rintro ⟨k, rfl, h1, h2⟩; exact ⟨(k - i).toNat, by omega, by simp; omega⟩

/-- The fragment's theorem: an expression of the fragment at `(j, k)`,
`k ≤ j`, at each depth up to `k`, is `unknown` or has a value as its
denotation says at `(j, k)`. By induction on the level, then the depth,
then the expression. -/
theorem Frag.sound : ∀ {j k}, k ≤ j → Sound χ w j k := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ihj =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k ihk =>
      intro hkj ρ δ κ e h
      exact Frag.sound_step hkj (fun j' hj' k' hk' => ihj j' hj' hk') (fun k' hk' => ihk k' hk' (by omega)) h rfl rfl

/-- The theorem at every depth, for an expression of the fragment at
every level. -/
theorem Frag.good {ρ δ κ e} (h : ∀ N, Frag χ w N N ρ δ κ e) (n σ) :
    Good (sem (.classical χ) w n σ ρ e) fun R => ∀ N, FitsD χ w N N κ (den δ e) R := fun k => by
  obtain ⟨R, e, hR⟩ := Frag.sound (Nat.le_refl n) (h n) n (Nat.le_refl _) σ k
  refine ⟨R, e, fun N => ?_⟩
  rcases Nat.le_total N n with hN | hN
  · exact FitsD.mono (Below.diag hN) hR
  · exact (Frag.sound (Nat.le_refl N) (h N) n hN σ).ok e

/-- Where it answers, a Boolean of the fragment answers its denotation:
so over two environments whose names denote alike (one `δ`), the same
values however they are written, it answers alike. -/
theorem Frag.twins {δ ρ₁ ρ₂ p} (h₁ : ∀ N, Frag χ w N N ρ₁ δ .bool p) (h₂ : ∀ N, Frag χ w N N ρ₂ δ .bool p)
    {n₁ n₂ σ₁ σ₂ R₁ R₂}
    (e₁ : sem (.classical χ) w n₁ σ₁ ρ₁ p = .ok R₁) (e₂ : sem (.classical χ) w n₂ σ₂ ρ₂ p = .ok R₂) :
    R₁ = R₂ := by
  obtain ⟨q₁, d₁, b₁, rfl, hb₁⟩ := (Frag.sound (Nat.le_refl _) (h₁ n₁) n₁ (Nat.le_refl _) σ₁).ok e₁
  obtain ⟨q₂, d₂, b₂, rfl, hb₂⟩ := (Frag.sound (Nat.le_refl _) (h₂ n₂) n₂ (Nat.le_refl _) σ₂).ok e₂
  rw [d₁] at d₂
  obtain rfl := D.mk_inj d₂
  rw [← hb₂] at hb₁
  rw [Bool.eq_iff_iff.2 hb₁]

/-! ## An example: a recursive function -/

/-- Names that denote nothing, and the kinds of the examples' sets and
recursive functions: functions to `κ`, sets of atoms. -/
noncomputable def exδ (κ : Kind) : DEnv where
  val _ := ⟨.bool, False⟩
  op _ _ := ⟨.bool, False⟩
  choose _ := .int 0
  kind
    | .bind .recfcn _ _ _ => .fcn κ
    | _ => .set .atom

/-- `f[x \in {0, 1}] == IF x = 0 THEN 7 ELSE f[x - 1]`'s body, as the
parser gives it. -/
def exBody : Expr :=
  .letIn "f" [] (.name "$self") (.op "IF" [.op "=" [.name "x", .int 0], .int 7,
    .op "app" [.name "f", .op "-" [.name "x", .int 1]]])

/-- `f[x \in {0, 1}] == IF x = 0 THEN 7 ELSE f[x - 1]`. -/
def exF : Expr := .bind .recfcn "x" (.op "{}" [.int 0, .int 1]) exBody

theorem den_exSet (κ) : den (exδ κ) (.op "{}" [.int 0, .int 1]) =
    ⟨.set .atom, ((fun v => v = .int 0 ∨ v = .int 1) : Val → Prop)⟩ := by
  rw [den_lit rfl]
  simp [D.lit, dens, den]

/-- The body with `f` a function `G` on `P`, at `m`. -/
theorem den_exBody (P : Val → Prop) (G : Val → Val) (m : Int) :
    den (((exδ .atom).bind "$self" ⟨.fcn .atom, (P, G)⟩).bind "x" ⟨.atom, .int m⟩) exBody =
      if m = 0 then ⟨.atom, .int 7⟩ else ⟨.atom, G (.int (m - 1))⟩ := by
  by_cases hm : m = 0 <;> simp [exBody, den, DEnv.bind, Den.eqv, D.holds, D.intOps, D.arith, hm]

/-- The premise of `Frag.recfcn` holds: `7` at both solves the body. -/
theorem exF_solved : ∃ G : Val → Den .atom, ∀ v, (den (exδ .atom) (.op "{}" [.int 0, .int 1])).get (.set .atom) v →
    G v = (den (((exδ .atom).bind "$self" ⟨.fcn .atom,
      ((den (exδ .atom) (.op "{}" [.int 0, .int 1])).get (.set .atom), G)⟩).bind "x" ⟨.atom, v⟩) exBody).get .atom := by
  refine ⟨fun _ => .int 7, fun v hv => ?_⟩
  simp only [den_exSet, D.get_mk] at hv ⊢
  rcases hv with rfl | rfl <;> rw [den_exBody] <;> simp

/-- So its denotation is `7` at both. -/
theorem den_exF_app {m : Int} (hm : m = 0 ∨ m = 1) :
    den (exδ .atom) (.op "app" [exF, .int m]) = ⟨.atom, .int 7⟩ := by
  have hfix := D.fix_spec (body := fun F v =>
    (den (((exδ .atom).bind "$self" ⟨.fcn .atom, F⟩).bind "x" ⟨.atom, v⟩) exBody).get .atom) exF_solved
  simp only [den_exSet, D.get_mk] at hfix
  have h0 := hfix (.int 0) (.inl rfl)
  rw [den_exBody] at h0
  simp only [ite_true, D.get_mk] at h0
  have h1 := hfix (.int 1) (.inr rfl)
  rw [den_exBody] at h1
  rw [ite_eq_right (by decide), show (1 - 1 : Int) = 0 from rfl, D.get_mk] at h1
  simp only [den, exF, den_exSet, D.get_mk]
  rcases hm with rfl | rfl
  · exact congrArg _ h0
  · exact congrArg _ (h1.trans h0)

/-- The names `exF` uses as builtins. -/
def exBuiltins (w : World) : Prop := ∀ o ∈ ["{}", "=", "IF", "app", "-"], w.defs.lookup o = none

/-- `exF` is in the fragment at every depth, from the empty environment. -/
theorem exF_frag (hw : exBuiltins w) (j k) : Frag χ w j k [] (exδ .atom) (.fcn .atom) exF := by
  have bi : ∀ {ρ : Env} {o}, o ∈ ["{}", "=", "IF", "app", "-"] → ρ.lookup o = none → Builtin w ρ o :=
    fun ho hρ => ⟨hρ, hw _ ho⟩
  refine .recfcn (.lit (bi (by simp) rfl) rfl fun t ht => ?_) (.inl trivial) rfl exF_solved fun j' k' _ F v hF hv => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact .int _
  simp only [den_exSet, D.get_mk] at hv
  have va : v.atom := by rcases hv with rfl | rfl <;> rfl
  refine .letIn (.ite (bi (by simp) (by simp)) (.eq (κ := .atom) (bi (by simp) (by simp))
    (.val (V := v) rfl ⟨v, by simp [DEnv.bind], va, rfl⟩) (.int 0)) (fun _ => .int 7) fun hne => ?_)
  have hv1 : v = .int 1 := hv.resolve_left fun h => hne (by subst h; simp [den, DEnv.bind, Den.eqv, D.holds])
  subst hv1
  have hself : Frag χ w j' k' [("x", .val (.int 1)), ("$self", .val F)]
      (((exδ .atom).bind "$self" (den (exδ .atom) exF)).bind "x" ⟨.atom, .int 1⟩) (.fcn .atom) (.name "$self") :=
    .val (V := F) rfl hF
  refine .app (bi (by simp) (by simp)) (.defn rfl hself (by simp only [DEnv.bind, ite_eq_left]; rfl))
    (.arith (bi (by simp) (by simp)) (by simp) (.val (V := .int 1) rfl ⟨.int 1, by simp [DEnv.bind], rfl, rfl⟩) (.int 1)
      ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith]⟩)
    ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith], ?_⟩
  simp [den, DEnv.bind, exδ, Kind.elem, D.lit, dens]

/-- So `f[1]` is never `undef`: at any depth it is `unknown` or `7`. -/
theorem exF_one (hw : exBuiltins w) (n σ) :
    Good (sem (.classical χ) w n σ [] (.op "app" [exF, .int 1])) (· = .int 7) := by
  refine (Frag.good (fun N => .app ⟨rfl, hw _ (by simp)⟩ (exF_frag hw N N) (.int 1)
    ⟨.int 1, rfl, by simp [den, exF, exδ, Kind.elem, D.lit, dens]⟩)
    n σ).imp fun R hR => ?_
  obtain ⟨d, dd, -, rfl⟩ := hR 0
  rw [den_exF_app (.inr rfl)] at dd
  exact (D.mk_inj dd).symm

/-! ## An example: a recursive function to sets -/

/-- `f[x \in {0, 1}] == IF x = 0 THEN {} ELSE f[x - 1] \cup {x}`'s body,
as the parser gives it. -/
def exGBody : Expr :=
  .letIn "f" [] (.name "$self") (.op "IF" [.op "=" [.name "x", .int 0], .op "{}" [],
    .op "\\cup" [.op "app" [.name "f", .op "-" [.name "x", .int 1]], .op "{}" [.name "x"]]])

/-- `f[x \in {0, 1}] == IF x = 0 THEN {} ELSE f[x - 1] \cup {x}`. -/
def exG : Expr := .bind .recfcn "x" (.op "{}" [.int 0, .int 1]) exGBody

/-- The kind of `exG`'s values, sets of atoms. -/
abbrev setκ : Kind := .set .atom

/-- The body at `0`: the empty set. -/
theorem den_exGBody_zero (P : Val → Prop) (G : Val → Den setκ) :
    den (((exδ setκ).bind "$self" ⟨.fcn setκ, (P, G)⟩).bind "x" ⟨.atom, .int 0⟩) exGBody =
      ⟨setκ, ((fun _ => False) : Val → Prop)⟩ := by
  simp [exGBody, den, dens, DEnv.bind, Den.eqv, D.holds, D.lit, exδ, Kind.elem]

/-- The body at `m ≠ 0`, `f` a function `G` on `P` with `Q` at `m - 1`. -/
theorem den_exGBody_succ (P : Val → Prop) (G : Val → Den setκ) {m : Int} (hm : m ≠ 0) :
    den (((exδ setκ).bind "$self" ⟨.fcn setκ, (P, G)⟩).bind "x" ⟨.atom, .int m⟩) exGBody =
      ⟨setκ, ((fun v => G (.int (m - 1)) v ∨ v = .int m) : Val → Prop)⟩ := by
  simp [exGBody, den, dens, DEnv.bind, Den.eqv, D.holds, D.intOps, D.arith, hm, D.lit, D.setOp, Den.mem, exδ, Kind.elem]

open Classical in
/-- The premise of `Frag.recfcn` holds: `{}` at `0` and `{1}` at `1` solve
the body. -/
theorem exG_solved : ∃ G : Val → Den setκ, ∀ v, (den (exδ setκ) (.op "{}" [.int 0, .int 1])).get (.set .atom) v →
    G v = (den (((exδ setκ).bind "$self" ⟨.fcn setκ,
      ((den (exδ setκ) (.op "{}" [.int 0, .int 1])).get (.set .atom), G)⟩).bind "x" ⟨.atom, v⟩) exGBody).get setκ := by
  refine ⟨fun v => if v = .int 0 then fun _ => False else fun u => u = .int 1, fun v hv => ?_⟩
  simp only [den_exSet, D.get_mk] at hv ⊢
  rcases hv with rfl | rfl
  · rw [den_exGBody_zero]; simp
  · rw [den_exGBody_succ _ _ (by decide)]
    simp

/-- So its denotation at `1` is `{1}`. -/
theorem den_exG_app : den (exδ setκ) (.op "app" [exG, .int 1]) =
    ⟨setκ, ((fun v => False ∨ v = .int 1) : Val → Prop)⟩ := by
  have hfix := D.fix_spec (body := fun F v =>
    (den (((exδ setκ).bind "$self" ⟨.fcn setκ, F⟩).bind "x" ⟨.atom, v⟩) exGBody).get setκ) exG_solved
  simp only [den_exSet, D.get_mk] at hfix
  have h0 := hfix (.int 0) (.inl rfl)
  rw [den_exGBody_zero, D.get_mk] at h0
  have h1 := hfix (.int 1) (.inr rfl)
  rw [den_exGBody_succ _ _ (by decide), D.get_mk, show (1 - 1 : Int) = 0 from rfl] at h1
  have dG : den (exδ setκ) exG = ⟨.fcn setκ, (((fun v => v = .int 0 ∨ v = .int 1) : Val → Prop),
      D.fix setκ (fun v => v = .int 0 ∨ v = .int 1) fun F v =>
        (den (((exδ setκ).bind "$self" ⟨.fcn setκ, F⟩).bind "x" ⟨.atom, v⟩) exGBody).get setκ)⟩ := by
    unfold exG; rw [den_recfcn rfl, den_exSet, D.get_mk]
  simp only [den, dG, D.get_mk]
  rw [h1, h0]

/-- The names `exG` uses as builtins. -/
def exGBuiltins (w : World) : Prop := ∀ o ∈ ["{}", "=", "IF", "app", "-", "\\cup"], w.defs.lookup o = none

/-- `exG` is in the fragment at every level and depth, from the empty
environment. -/
theorem exG_frag (hw : exGBuiltins w) (j k) : Frag χ w j k [] (exδ setκ) (.fcn setκ) exG := by
  have bi : ∀ {ρ : Env} {o}, o ∈ ["{}", "=", "IF", "app", "-", "\\cup"] → ρ.lookup o = none → Builtin w ρ o :=
    fun ho hρ => ⟨hρ, hw _ ho⟩
  refine .recfcn (.lit (bi (by simp) rfl) rfl fun t ht => ?_) (.inl trivial) rfl exG_solved fun j' k' _ F v hF hv => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact .int _
  simp only [den_exSet, D.get_mk] at hv
  have va : v.atom := by rcases hv with rfl | rfl <;> rfl
  refine .letIn (.ite (bi (by simp) (by simp)) (.eq (κ := .atom) (bi (by simp) (by simp))
    (.val (V := v) rfl ⟨v, by simp [DEnv.bind], va, rfl⟩) (.int 0)) (fun _ => .lit (bi (by simp) (by simp)) rfl
      fun t ht => by cases ht) fun hne => ?_)
  have hv1 : v = .int 1 := hv.resolve_left fun h => hne (by subst h; simp [den, DEnv.bind, Den.eqv, D.holds])
  subst hv1
  have hself : Frag χ w j' k' [("x", .val (.int 1)), ("$self", .val F)]
      (((exδ setκ).bind "$self" (den (exδ setκ) exG)).bind "x" ⟨.atom, .int 1⟩) (.fcn setκ) (.name "$self") :=
    .val (V := F) rfl hF
  refine .cup (bi (by simp) (by simp))
    (.app (bi (by simp) (by simp)) (.defn rfl hself (by simp only [DEnv.bind, ite_eq_left]; rfl))
      (.arith (bi (by simp) (by simp)) (by simp) (.val (V := .int 1) rfl ⟨.int 1, by simp [DEnv.bind], rfl, rfl⟩)
        (.int 1) ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith]⟩)
      ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith], ?_⟩)
    (.lit (bi (by simp) (by simp)) rfl fun t ht => ?_)
  · simp [den, DEnv.bind, exδ, Kind.elem, D.lit, dens]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact .val (V := .int 1) rfl ⟨.int 1, by simp [DEnv.bind], rfl, rfl⟩

/-- So `f[1]` is never `undef`: at any depth it is `unknown` or a set
whose only member is `1`, membership in it answering so at every depth. -/
theorem exG_one (hw : exGBuiltins w) (n σ) :
    Good (sem (.classical χ) w n σ [] (.op "app" [exG, .int 1])) fun R => ∀ N, Atoms χ w N R (· = .int 1) := by
  refine (Frag.good (fun N => .app ⟨rfl, hw _ (by simp)⟩ (exG_frag hw N N) (.int 1)
    ⟨.int 1, rfl, by simp [den, exG, exδ, Kind.elem, D.lit, dens]⟩)
    n σ).imp fun R hR N => ?_
  obtain ⟨S, d, hA⟩ := hR N
  rw [den_exG_app] at d
  obtain rfl := D.mk_inj d
  exact Atoms.congr hA fun v => by simp

/-! ## An example: a recursive function to functions -/

/-- The kind of `exH`'s values, functions to atoms. -/
abbrev tκ : Kind := .fcn .atom

/-- Names that denote nothing; `exH` a function to `tκ`, tuples of atoms,
sets of atoms. -/
noncomputable def exHδ : DEnv where
  val _ := ⟨.bool, False⟩
  op _ _ := ⟨.bool, False⟩
  choose _ := .int 0
  kind
    | .bind .recfcn _ _ _ => .fcn tκ
    | .op "<<>>" _ => tκ
    | _ => .set .atom

/-- `f[x \in {0, 1}] == IF x = 0 THEN <<0>> ELSE <<f[x - 1][1] + 1>>`'s
body, as the parser gives it. -/
def exHBody : Expr :=
  .letIn "f" [] (.name "$self") (.op "IF" [.op "=" [.name "x", .int 0], .op "<<>>" [.int 0],
    .op "<<>>" [.op "+" [.op "app" [.op "app" [.name "f", .op "-" [.name "x", .int 1]], .int 1], .int 1]]])

/-- `f[x \in {0, 1}] == IF x = 0 THEN <<0>> ELSE <<f[x - 1][1] + 1>>`. -/
def exH : Expr := .bind .recfcn "x" (.op "{}" [.int 0, .int 1]) exHBody

/-- `<<c>>`, denoted. -/
noncomputable def tup (c : Int) : Den tκ := (D.table .atom [(.int 1, ⟨.atom, .int c⟩)]).get tκ

theorem tup_app (c : Int) : (tup c).2 (.int 1) = .int c := by
  simp only [tup, D.table, D.get_mk]
  exact D.tableG_eq (by simp) (List.mem_singleton.2 rfl)

theorem den_exHSet : den exHδ (.op "{}" [.int 0, .int 1]) =
    ⟨.set .atom, ((fun v => v = .int 0 ∨ v = .int 1) : Val → Prop)⟩ := by
  rw [den_lit rfl]
  simp [D.lit, dens, den]

/-- The body at `0`. -/
theorem den_exHBody_zero (P : Val → Prop) (G : Val → Den tκ) :
    den ((exHδ.bind "$self" ⟨.fcn tκ, (P, G)⟩).bind "x" ⟨.atom, .int 0⟩) exHBody = D.table .atom [(.int 1, ⟨.atom, .int 0⟩)] := by
  simp [exHBody, den, dens, DEnv.bind, Den.eqv, D.holds, exHδ, Kind.elem, keys]

/-- The body at `m ≠ 0`, `f` a function `G` with `G (m - 1)` mapping `1` to `c`. -/
theorem den_exHBody_succ (P : Val → Prop) (G : Val → Den tκ) {m c : Int} (hm : m ≠ 0)
    (hc : (G (.int (m - 1))).2 (.int 1) = .int c) :
    den ((exHδ.bind "$self" ⟨.fcn tκ, (P, G)⟩).bind "x" ⟨.atom, .int m⟩) exHBody =
      D.table .atom [(.int 1, ⟨.atom, .int (c + 1)⟩)] := by
  simp [exHBody, den, dens, DEnv.bind, Den.eqv, D.holds, D.intOps, D.arith, hm, hc, exHδ, Kind.elem, keys]

open Classical in
/-- The premise of `Frag.recfcn` holds: `<<0>>` at `0` and `<<1>>` at `1`
solve the body. -/
theorem exH_solved : ∃ G : Val → Den tκ, ∀ v, (den exHδ (.op "{}" [.int 0, .int 1])).get (.set .atom) v →
    G v = (den ((exHδ.bind "$self" ⟨.fcn tκ,
      ((den exHδ (.op "{}" [.int 0, .int 1])).get (.set .atom), G)⟩).bind "x" ⟨.atom, v⟩) exHBody).get tκ := by
  refine ⟨fun v => if v = .int 0 then tup 0 else tup 1, fun v hv => ?_⟩
  simp only [den_exHSet, D.get_mk] at hv ⊢
  rcases hv with rfl | rfl
  · rw [den_exHBody_zero]; simp [tup]
  · rw [den_exHBody_succ _ _ (c := 0) (by decide) (by simp [tup_app])]; simp [tup]

/-- The function `exH` denotes. -/
noncomputable def fixH : Val → Den tκ :=
  D.fix tκ (fun v => v = .int 0 ∨ v = .int 1) fun F v =>
    (den ((exHδ.bind "$self" ⟨.fcn tκ, F⟩).bind "x" ⟨.atom, v⟩) exHBody).get tκ

theorem den_exH : den exHδ exH = ⟨.fcn tκ, ((fun v => v = .int 0 ∨ v = .int 1), fixH)⟩ := by
  unfold exH; rw [den_recfcn rfl, den_exHSet, D.get_mk]; rfl

/-- So `f[0]` is `<<0>>` and `f[1]` is `<<1>>`. -/
theorem fixH_zero : fixH (.int 0) = tup 0 := by
  have hfix := D.fix_spec (body := fun F v =>
    (den ((exHδ.bind "$self" ⟨.fcn tκ, F⟩).bind "x" ⟨.atom, v⟩) exHBody).get tκ) exH_solved
  simp only [den_exHSet, D.get_mk] at hfix
  rw [fixH, hfix (.int 0) (.inl rfl), den_exHBody_zero]; rfl

theorem fixH_one : fixH (.int 1) = tup 1 := by
  have hfix := D.fix_spec (body := fun F v =>
    (den ((exHδ.bind "$self" ⟨.fcn tκ, F⟩).bind "x" ⟨.atom, v⟩) exHBody).get tκ) exH_solved
  simp only [den_exHSet, D.get_mk] at hfix
  rw [fixH, hfix (.int 1) (.inr rfl), den_exHBody_succ _ _ (c := 0) (by decide)]
  · rfl
  · exact (congrArg (fun G : Den tκ => G.2 (.int 1)) fixH_zero).trans (tup_app 0)

/-- The names `exH` uses as builtins. -/
def exHBuiltins (w : World) : Prop := ∀ o ∈ ["{}", "=", "IF", "app", "-", "+", "<<>>"], w.defs.lookup o = none

/-- `exH` is in the fragment at every level and depth, from the empty
environment: its body a `Table`. -/
theorem exH_frag (hw : exHBuiltins w) (j k) : Frag χ w j k [] exHδ (.fcn tκ) exH := by
  have bi : ∀ {ρ : Env} {o}, o ∈ ["{}", "=", "IF", "app", "-", "+", "<<>>"] → ρ.lookup o = none → Builtin w ρ o :=
    fun ho hρ => ⟨hρ, hw _ ho⟩
  refine .recfcn (.lit (bi (by simp) rfl) rfl fun t ht => ?_)
    (.inr ⟨.atom, rfl, trivial, fun v F => .letIn (.ite (bi (by simp) rfl) (.tuple (bi (by simp) rfl))
      (.tuple (bi (by simp) rfl)))⟩) rfl exH_solved fun j' k' _ F v hF hv => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact .int _
  simp only [den_exHSet, D.get_mk] at hv
  have va : v.atom := by rcases hv with rfl | rfl <;> rfl
  refine .letIn (.ite (bi (by simp) (by simp)) (.eq (κ := .atom) (bi (by simp) (by simp))
    (.val (V := v) rfl ⟨v, by simp [DEnv.bind], va, rfl⟩) (.int 0))
      (fun _ => .tuple (bi (by simp) (by simp)) rfl fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; exact .int 0) fun hne => ?_)
  have hv1 : v = .int 1 := hv.resolve_left fun h => hne (by subst h; simp [den, DEnv.bind, Den.eqv, D.holds])
  subst hv1
  have hself : Frag χ w j' k' [("x", .val (.int 1)), ("$self", .val F)]
      ((exHδ.bind "$self" (den exHδ exH)).bind "x" ⟨.atom, .int 1⟩) (.fcn tκ) (.name "$self") :=
    .val (V := F) rfl hF
  refine .tuple (bi (by simp) (by simp)) rfl fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  refine .arith (bi (by simp) (by simp)) (by simp) (.app (bi (by simp) (by simp))
    (.app (bi (by simp) (by simp)) (.defn rfl hself rfl)
      (.arith (bi (by simp) (by simp)) (by simp) (.val (V := .int 1) rfl ⟨.int 1, by simp [DEnv.bind], rfl, rfl⟩)
        (.int 1) ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith]⟩)
      ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith], ?_⟩) (.int 1) ⟨.int 1, rfl, ?_⟩) (.int 1) ⟨.int 1, ?_⟩
  all_goals have dH : den exHδ (.bind .recfcn "x" (.op "{}" [.int 0, .int 1]) exHBody) = _ := den_exH
  · simp only [dH]; simp [den, DEnv.bind]
  · simp only [dH]; simp [den, DEnv.bind, D.intOps, D.arith, fixH_zero, tup, D.table]
  · simp only [dH]; simp [den, DEnv.bind, D.intOps, D.arith, fixH_zero, tup_app]

/-- So `f[1][1]` denotes `1`. -/
theorem den_exH_app : den exHδ (.op "app" [.op "app" [exH, .int 1], .int 1]) = ⟨.atom, .int 1⟩ := by
  simp [den, den_exH, fixH_one, tup_app]

/-- So `f[1][1]` is never `undef`: at any depth it is `unknown` or `1`,
though `f[1]` is a function, the body's `f[x - 1]` applied in turn. -/
theorem exH_one (hw : exHBuiltins w) (n σ) :
    Good (sem (.classical χ) w n σ [] (.op "app" [.op "app" [exH, .int 1], .int 1])) (· = .int 1) := by
  refine (Frag.good (fun N => .app ⟨rfl, hw _ (by simp)⟩ (.app ⟨rfl, hw _ (by simp)⟩ (exH_frag hw N N) (.int 1)
    ⟨.int 1, rfl, by simp [den_exH]⟩) (.int 1) ⟨.int 1, rfl, by simp [den, den_exH, fixH_one, tup, D.table]⟩)
    n σ).imp fun R hR => ?_
  obtain ⟨d, dd, -, rfl⟩ := hR 0
  rw [den_exH_app] at dd
  exact (D.mk_inj dd).symm

/-! ## An example: an operator as an argument -/

/-- A module defining `Apply(F, x) == F(x)`. -/
def applyW : World := { defs := [("Apply", .op ["F", "x"] (.op "F" [.name "x"]) [])] }

/-- `Apply(LAMBDA y : y + 1, 2)`. -/
def exApply : Expr := .op "Apply" [.lambda ["y"] (.op "+" [.name "y", .int 1]), .int 2]

/-- Its names and operators as they denote: `x` and `y` are `2`, `F` and
`Apply` give `3`. -/
def applyδ : DEnv where
  val x := if x = "x" ∨ x = "y" then ⟨.atom, .int 2⟩ else ⟨.bool, False⟩
  op o _ := if o = "F" ∨ o = "Apply" then ⟨.atom, .int 3⟩ else ⟨.bool, False⟩
  choose _ := .int 0
  kind _ := .atom

/-- `exApply` is in the fragment: the `LAMBDA` passed for `F`, `F(x)` a call. -/
theorem exApply_frag (j k) : Frag χ applyW j k [] applyδ .atom exApply := by
  have hx : Frag χ applyW j k [("F", .op ["y"] (.op "+" [.name "y", .int 1]) []), ("x", .expr (.int 2) [])]
      applyδ .atom (.name "x") := .defn (δ' := applyδ) rfl (.int 2) rfl
  refine .call (δ' := applyδ) rfl rfl (.call (δ' := applyδ) rfl rfl (.arith ⟨rfl, rfl⟩ (by simp) (.defn (δ' := applyδ) rfl hx rfl)
    (.int 1) ⟨.int 3, rfl⟩) rfl) rfl

/-- So `Apply(LAMBDA y : y + 1, 2)` is never `undef`: at any depth it is
`unknown` or `3`. -/
theorem exApply_three (n σ) : Good (sem (.classical χ) applyW n σ [] exApply) (· = .int 3) :=
  (Frag.good (fun N => exApply_frag N N) n σ).imp fun R hR => by
    obtain ⟨d, dd, -, rfl⟩ := hR 0
    have : den applyδ exApply = ⟨.atom, .int 3⟩ := rfl
    rw [this] at dd
    exact (D.mk_inj dd).symm

end

end Manyanlib.Ref
