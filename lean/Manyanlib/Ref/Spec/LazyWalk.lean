import Manyanlib.Ref.Spec.LazyRep

/-!
# What the walk reads of an expression, and the headlines

`lazyE?` (`LazyRep.lean`'s values: `LRep`, `KRep`, `DRep`) reads an expression whose value ref keeps partly unevaluated: its
soundness `lazyE_rep`, the module's definitions and operators it reads (`lazyDefs`, `lazyOps`) and the headlines `model_assume_lazy`
and `model_invariant_lazy`.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env} {w : World}

/-! ## `lazyE`: what the walk reads of an expression -/

/-- A name bound to an expression means it. -/
theorem den_name_exp {ρ : Scope U} {x : _root_.String} {e : Exp U} (hl : ρ.lookup x = some (.exp e)) :
    M.den ρ (.name x) = e := by simp [den, hl]

/-- A name means the same where two scopes bind it alike. -/
theorem den_name_eq {ρ ρ' : Scope U} {x : _root_.String} (hl : ρ.lookup x = ρ'.lookup x) :
    M.den ρ (.name x) = M.den ρ' (.name x) := by simp only [den, hl]

omit M in
/-- A name is read as its binding, wherever two environments bind it alike. -/
theorem ev_name_congr {w : World} {n : _root_.Nat} {σ : St} {ρ₁ ρ₂ : Env} {x : _root_.String}
    (h : ρ₁.lookup x = ρ₂.lookup x) : (tie Oracle.exec w n).ev σ ρ₁ (.name x) = (tie Oracle.exec w n).ev σ ρ₂ (.name x) := by
  cases n with
  | zero => rfl
  | succ i => rw [ev_succ, ev_succ]; simp only [Ctx.eval, lookup_eq, h]

/-- Whether `e` is an element the walk reads at depth `d` of a tuple or a record: `lazyB?` reads it, or it is a definition of `Ls`
of the depth. -/
def lazyBL? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (d : _root_.Nat) (e : Expr) : Bool :=
  lazyB? θ O R d e || match e with
    | .name x => Ls.any fun p => p.1 == x && p.2 == d
    | _ => false

/-- Whether `e` is a record or a tuple, `[a1 |-> e1, ..., an |-> en]` or `<<e1, ..., en>>`, of elements `lazyBL?` reads at depth `k`: the
definition of one `Ls` has as `1000 + k`. -/
def keyShape? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (k : _root_.Nat) : Expr → Bool
  | .record fs => fs.all fun fe => lazyBL? θ O R Ls k fe.2
  | .op "<<>>" es => es.all (lazyBL? θ O R Ls k)
  | _ => false

/-- Whether `e` is a record or a tuple the walk reads at depth `k`: the name of a definition `Ls` has as `1000 + k`, or one written
out (`keyShape?`). -/
def kOp? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (k : _root_.Nat) (e : Expr) : Bool :=
  (match e with
    | .name x => Ls.any fun p => p.1 == x && p.2 == 1000 + k
    | _ => false) || keyShape? θ O R Ls k e

/-- `<<e1, ..., en>>[a]` of elements `lazyBL?` reads at depth `d` and an argument of the fragment: ref writes the tuple
out, its elements functions kept unevaluated or not, and `f[a]` is one of them. -/
def tupleAt? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (d : _root_.Nat) (f a : Expr) : Bool :=
  match f with
  | .op "<<>>" es => es.all (lazyBL? θ O R Ls d) && core? θ O R a
  | _ => false

/-- `[a1 |-> e1, ..., an |-> en].a` of elements `lazyBL?` reads at depth `d` and an argument of the fragment: as `tupleAt?`,
with a record. -/
def recordAt? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (d : _root_.Nat) (f a : Expr) : Bool :=
  match f with
  | .record fs => fs.all (fun fe => lazyBL? θ O R Ls d fe.2) && core? θ O R a
  | _ => false

/-- `[x \in S |-> e][a]` of an `S` and an argument of the fragment and an `e` that `lazyB?` reads at depth `d`, where `x` is bound
to a value (so `e` is read where `x` is of the fragment): ref writes the function out over the set `S`, each value a function kept unevaluated or not, and `f[a]` is one of them. -/
def fcnAt? (θ : Kinds) (O R : List _root_.String) (d : _root_.Nat) (f a : Expr) : Bool :=
  match f with
  | .bind .fcn x s b => core? θ O R s && !decide (x ∈ reserved) && !decide (x ∈ R) && lazyB? θ O R d b && core? θ O R a
  | _ => false

/-- A record or a tuple the module defines, whose elements are of depth `d`, which `Ls` has as `1000 + d`, or `[f EXCEPT ![k] = e]` of
one, for a key `k` of the fragment and a value `e` of it, where `@` is none of the names it reads: ref's value is a function written out,
`KRep` has it. -/
def keyedF? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (d : _root_.Nat) : Expr → Bool
  | .name x => Ls.any fun p => p.1 == x && p.2 == 1000 + d
  | .except (.name x) [([k], e)] =>
    (Ls.any fun p => p.1 == x && p.2 == 1000 + d) && core? θ O R k && core? θ O ("@" :: R) e && !O.contains "@"
  | _ => false

/-- `f[a]` of such a function `f` and an argument of the fragment. -/
def keyedAt? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (d : _root_.Nat) (f a : Expr) : Bool :=
  keyedF? θ O R Ls d f && core? θ O R a

/-- A set written out with an element. -/
def hasElem? : Val → Bool
  | .set (_ :: _) => true
  | _ => false

/-- The set literal `{}`. -/
def emptyE : Expr → Bool
  | .op "{}" [] => true
  | _ => false

/-- The set literal `{}`, as `emptyE` reads it. -/
theorem emptyE_eq {e : Expr} (h : emptyE e = true) : e = .op "{}" [] := by
  unfold emptyE at h; split at h <;> simp_all

/-- A set literal of at least one element. -/
def enumE? : Expr → Bool
  | .op "{}" es => !es.isEmpty
  | _ => false

/-- A set literal of at least one element, whatever the elements are, or `UNION` of a set literal of such sets and `{}`, with
one such set at least: ref writes its value out with an element, and every model has a member of what it means
(`hasE_rep`). -/
def hasE? : Expr → Bool
  | .op "UNION" [.op "{}" ss] => ss.any enumE? && ss.all fun s => enumE? s || emptyE s
  | e => enumE? e

/-- An operator the walk reads at a call: its name, how it reads each argument (`0`: an expression of the fragment, `k + 1`:
an expression read at depth `k`), and the depth of its value. -/
abbrev OpL := _root_.String × List _root_.Nat × _root_.Nat

/-- An argument that is not of the fragment, passed on as it is written: no `LAMBDA`, and a name only of `Ls`. -/
def lazyArg? (Ls : List (_root_.String × _root_.Nat)) : Expr → Bool
  | .lambda .. => false
  | .name g => Ls.any (·.1 == g)
  | _ => true

/-- Whether `e` is an expression the walk reads, at depth `d`: of the fragment or a function `[x \in Nat |-> e']`
(`lazyB?`); a definition of `Ls` of the depth; `f[a]` of a function at depth `d + 1` and an argument of the
fragment, or of a tuple or a record of elements `lazyB?` reads at depth `d` (`tupleAt?`, `recordAt?`), or of a function literal over a set of the fragment whose body `lazyB?` reads at depth `d` (`fcnAt?`); `[f EXCEPT ![k1]..[kn] = c, ...]` of a function at depth `d`, keys of the fragment and `c` of the fragment, a literal or a name but `@`;
`LET x == b IN body` of a `b` `lazyB?` reads at depth `1` or `2` and a `body` it reads where `x` is of that depth, no name of the fragment
(`x` is in `R` there);
`=` and `#` of two expressions it reads written out, or at depth `1` or `2`, or of a function literal, a tuple, a record or a name and itself
(ref answers `e = e`, whatever `e` is), or of an expression `hasE?` accepts and `{}`; `~` of one it reads written out; `a \in b` and `a \notin b` of an `a` of the fragment and a `b` read at depth `1`, and `DOMAIN f` of a function at
depth `1` or `2`, at a depth of at least `1`; a call of an operator of `Os`, of its value's depth `d`, each argument of the fragment where the
operator reads it as `0`, else an expression read at the depth one less. -/
def lazyE? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (Os : List OpL)
    (d : _root_.Nat) (e : Expr) : Bool :=
  decide (d < 500) && (lazyB? θ O R d e ||
  match e with
  | .name x => Ls.any fun p => p.1 == x && p.2 == d
  | .except f us => lazyE? θ O R Ls Os d f &&
      us.all fun q => !q.1.isEmpty && q.1.all (core? θ O R ·) && (isAt q.2 || core? θ O R q.2 && plain q.2)
  | .letIn x ps b body => ps.isEmpty && !decide (x ∈ reserved) && !O.contains x && !Ls.any (·.1 == x) && !Os.any (·.1 == x) &&
      ((lazyB? θ O R 1 b && lazyE? θ O (x :: R) ((x, 1) :: Ls) Os d body) ||
       (lazyB? θ O R 2 b && lazyE? θ O (x :: R) ((x, 2) :: Ls) Os d body))
  | .op o args =>
    (Os.any fun q => q.1 == o && q.2.2 == d && q.2.1.length == args.length &&
      (args.zip q.2.1).attach.all fun x =>
        (x.1.2 == 0 && core? θ O R x.1.1 && !opArgLike O x.1.1) ||
        (x.1.2 != 0 && lazyArg? Ls x.1.1 && lazyE? θ O R Ls Os (x.1.2 - 1) x.1.1)) ||
    match args with
    | [a, b] => if o == "app" then (lazyE? θ O R Ls Os (d + 1) a && lazyE? θ O R Ls Os 0 b) || tupleAt? θ O R Ls d a b || recordAt? θ O R Ls d a b || fcnAt? θ O R d a b ||
        keyedAt? θ O R Ls d a b
      else if o == "/\\" || o == "\\/" || o == "=>" then lazyE? θ O R Ls Os 0 a && lazyE? θ O R Ls Os 0 b
      else if o == "\\in" || o == "\\notin" then core? θ O R a && lazyE? θ O R Ls Os 1 b
      else (o == "=" || o == "#") && ((a.same b && selfEq a) || (lazyE? θ O R Ls Os 0 a && lazyE? θ O R Ls Os 0 b) ||
        ((lazyE? θ O R Ls Os 1 a || lazyE? θ O R Ls Os 2 a) && (lazyE? θ O R Ls Os 1 b || lazyE? θ O R Ls Os 2 b)) ||
        ((kOp? θ O R Ls 1 a || kOp? θ O R Ls 2 a) && (kOp? θ O R Ls 1 b || kOp? θ O R Ls 2 b)) ||
        ((hasE? a && emptyE b) || (emptyE a && hasE? b)))
    | [f] => (o == "DOMAIN" && d != 0 && (lazyE? θ O R Ls Os 1 f || lazyE? θ O R Ls Os 2 f)) ||
      (o == "~" && lazyE? θ O R Ls Os 0 f)
    | _ => false
  | _ => false)
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have h1 : sizeOf x.val.1 < sizeOf args := List.sizeOf_lt_of_mem (List.of_mem_zip x.2).1; omega)

/-! ## A set with an element, whatever its elements are -/

/-- Putting a set in canonical form keeps its element. -/
theorem hasElem_canon {v : Val} (h : hasElem? v = true) : hasElem? v.canon = true := by
  match v, h with
  | .set (a :: l), _ =>
    rw [Val.canon]
    obtain ⟨b, hb, -⟩ := sortBy_complete (k := Val.code) (l := ((a :: l).attach.map fun ⟨a, _⟩ => a.canon)) (a := a.canon)
      (List.mem_map.2 ⟨⟨a, List.mem_cons_self⟩, List.mem_attach _ _, rfl⟩)
    generalize sortBy Val.code _ = r at hb
    cases r with
    | nil => cases hb
    | cons _ _ => rfl

/-- A set written out, with an element or without. -/
def isSet? : Val → Bool
  | .set _ => true
  | _ => false

/-- Putting a set in canonical form keeps it a set. -/
theorem isSet_canon {v : Val} (h : isSet? v = true) : isSet? v.canon = true := by
  match v, h with | .set _, _ => rw [Val.canon]; rfl

/-- No set with an element has the code of `{}`. -/
theorem code_ne_empty {a : Val} (h : hasElem? a = true) : a.code ≠ (Val.set []).code := by
  intro hc
  have hg0 : (Val.set []).ground = true := by simp [Val.ground]
  by_cases hg : a.ground = true
  · have := code_inj hg hg0 hc
    subst this; simp [hasElem?] at h
  · have hg' : a.ground = false := by simpa using hg
    simp [Val.code, hg', hg0, Val.enc] at hc

/-- `{vs}` of a nonempty list: a set written out with an element, each element one of `vs`, and each of `vs` one of them
or found equal to one by `=`. -/
theorem mkSet_ne {c : Ctx} {vs : List Val} {r : Val} (hne : vs ≠ []) (e : c.mkSet vs = .ok r) :
    ∃ out, r = .set out ∧ out ≠ [] ∧ (∀ m ∈ out, m ∈ vs) ∧ ∀ v ∈ vs, v ∈ out ∨ ∃ u ∈ out, c.eq v u = .ok true := by
  unfold Ctx.mkSet at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  rcases ed : c.distinct vs with _ | out
  · rw [ed] at e; cases e
  rw [ed] at e; cases e
  rw [distinct_eq] at ed
  obtain ⟨h1, -, h3⟩ := distinct_cover c vs [] out ed
  refine ⟨out, rfl, ?_, fun m hm => (h1 m hm).resolve_left (by simp), h3⟩
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  rcases h3 v hv with h | ⟨u, hu, -⟩
  · exact List.ne_nil_of_mem h
  · exact List.ne_nil_of_mem hu

/-- A set written out with an element, in canonical form: with an element, each one an element's canonical form. -/
theorem canon_set_ne {out : List Val} (hne : out ≠ []) :
    ∃ out', Val.canon (.set out) = .set out' ∧ out' ≠ [] ∧ ∀ m' ∈ out', ∃ m ∈ out, m' = m.canon := by
  rw [Val.canon]
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨b, hb, -⟩ := sortBy_complete (k := Val.code) (l := (out.attach.map fun ⟨a, _⟩ => a.canon)) (a := a.canon)
    (List.mem_map.2 ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩)
  refine ⟨_, rfl, List.ne_nil_of_mem hb, fun m' hm' => ?_⟩
  obtain ⟨⟨m, hm⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy _ hm')
  exact ⟨m, hm, rfl⟩

/-- A set in canonical form holds, for each element of the set, one of its code. -/
theorem canon_set_cover {out : List Val} {a : Val} (ha : a ∈ out) :
    ∃ out', Val.canon (.set out) = .set out' ∧ ∃ b ∈ out', b.code = a.canon.code := by
  rw [Val.canon]
  obtain ⟨b, hb, e⟩ := sortBy_complete (k := Val.code) (l := (out.attach.map fun ⟨a, _⟩ => a.canon)) (a := a.canon)
    (List.mem_map.2 ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩)
  exact ⟨_, rfl, b, hb, e⟩

/-- `force` leaves a set written out alone. -/
theorem force_set {c : Ctx} {l : List Val} : c.force (.set l) = pure (.set l) := rfl

/-- ref's value of `{}`. -/
theorem ev_empty {n : _root_.Nat} {σ : St} {ρ : Env} {v : Val}
    (hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "{}" []) = .ok v) : v = .set [] := by
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  simp only [Ctx.eval] at e5
  have hl : (tie Oracle.exec w j).lookup ρ "{}" = none := by
    rw [lookup_eq]; exact hc "{}" (by decide)
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := []) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_ok e5
  rcases e3 with ⟨h', -⟩ | ⟨vs', e3, e4⟩
  · exact absurd h' (by decide)
  have e4' : (tie Oracle.exec w j).mkSet vs' = .ok v₀ := e4
  obtain ⟨hl1, -⟩ := mapM_getElem e2
  obtain ⟨hl2, -⟩ := mapM_getElem e3
  have : vs' = [] := List.length_eq_zero_iff.1 (by rw [hl2, hl1]; rfl)
  subst this
  have : v₀ = .set [] := by
    unfold Ctx.mkSet at e4'
    split at e4'
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e4'
    · simp only [Ctx.distinct, List.foldlM, pure, Except.pure, Functor.map, Except.map] at e4'
      cases e4'; rfl
  subst this; simp [Val.canon, sortBy, sortBy.nub]

/-- ref's `=` of a set with an element and `{}`, either way round, answers `FALSE`. -/
theorem eq_set_empty {k : _root_.Nat} (hk : 2 ≤ k) {x : Val} {l : List Val} :
    (tie Oracle.exec w k).eq (.set (x :: l)) (.set []) = .ok false ∧
    (tie Oracle.exec w k).eq (.set []) (.set (x :: l)) = .ok false := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  refine ⟨?_, ?_⟩
  · show (tie Oracle.exec w (i + 1)).equal (.set (x :: l)) (.set []) = .ok false
    rfl
  · show (tie Oracle.exec w (i + 1)).equal (.set []) (.set (x :: l)) = .ok false
    rfl

/-- ref's value of `{e1, ..., en}` of at least one element, whatever the elements are: a set written out with an element,
each of its elements the canonical form of one of the elements' values, a set where each value is, and one with an element where
one value is, if `=` can tell it from `{}` (`2 ≤ j`). -/
theorem ev_enum {n : _root_.Nat} {σ : St} {ρ : Env} {es : List Expr} {v : Val}
    (hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none)
    (hne : es ≠ []) (ev : (tie Oracle.exec w n).ev σ ρ (.op "{}" es) = .ok v) :
    ∃ j out, n = j + 1 ∧ 1 ≤ j ∧ v = .set out ∧ out ≠ [] ∧ (∀ s ∈ es, ∃ x, (tie Oracle.exec w j).ev σ ρ s = .ok x) ∧
      ((∀ s ∈ es, ∀ x, (tie Oracle.exec w j).ev σ ρ s = .ok x → isSet? x = true) → (∀ m ∈ out, isSet? m = true) ∧
        (2 ≤ j → (∃ s ∈ es, ∃ x, (tie Oracle.exec w j).ev σ ρ s = .ok x ∧ hasElem? x = true) → ∃ m ∈ out, hasElem? m = true)) := by
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  simp only [Ctx.eval] at e5
  have hl : (tie Oracle.exec w j).lookup ρ "{}" = none := by
    rw [lookup_eq]; exact hc "{}" (by decide)
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := es) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_ok e5
  rcases e3 with ⟨h', -⟩ | ⟨vs', e3, e4⟩
  · exact absurd h' (by decide)
  have e4' : (tie Oracle.exec w j).mkSet vs' = .ok v₀ := e4
  obtain ⟨hl1, hv1⟩ := mapM_getElem e2
  obtain ⟨hl2, -⟩ := mapM_getElem e3
  have hvs' : vs' ≠ [] := fun h0 => hne (List.length_eq_zero_iff.1 (by rw [← hl1, ← hl2, h0]; rfl))
  obtain ⟨out, rfl, hne', hsub, hcov⟩ := mkSet_ne hvs' e4'
  obtain ⟨out', hc, hne'', hmem⟩ := canon_set_ne hne'
  have hev : ∀ s ∈ es, ∃ x, (tie Oracle.exec w j).ev σ ρ s = .ok x := fun s hs => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    exact ⟨_, operand_ok_iff.1 (hv1 i hi)⟩
  have hj : 1 ≤ j := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨x, ex⟩ := hev s hs
    cases j with
    | zero => exact absurd ex ev_zero
    | succ _ => omega
  refine ⟨j, out', rfl, hj, hc, hne'', hev, fun hall => ?_⟩
  have hvsel : ∀ x ∈ vs, isSet? x = true := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    exact hall _ (List.getElem_mem (hl1 ▸ hi)) _ (operand_ok_iff.1 (hv1 i (hl1 ▸ hi)))
  have hf : vs' = vs := by
    have := mapM_forced (tie Oracle.exec w j) (vs := vs) fun x hx => by
      have := hvsel x hx
      match x, this with | .set _, _ => exact force_set
    rw [this] at e3; cases e3; rfl
  subst hf
  refine ⟨fun m' hm' => ?_, fun hj2 ⟨s, hs, x, ex, hx⟩ => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hmem m' hm'
    exact isSet_canon (hvsel m (hsub m hm))
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have hxv : x ∈ vs' := by
      have := operand_ok_iff.1 (hv1 i (hl1 ▸ hi))
      rw [this] at ex; cases ex
      exact List.getElem_mem _
    obtain ⟨u, hu, hue⟩ : ∃ u ∈ out, hasElem? u = true := by
      rcases hcov x hxv with h | ⟨u, hu, hxu⟩
      · exact ⟨x, h, hx⟩
      · refine ⟨u, hu, ?_⟩
        match u, hvsel u (hsub u hu) with
        | .set (_ :: _), _ => rfl
        | .set [], _ =>
          match x, hx with
          | .set (_ :: _), _ => rw [(eq_set_empty hj2).1] at hxu; cases hxu
    obtain ⟨out'', hc'', b, hb, hcode⟩ := canon_set_cover hu
    rw [hc] at hc''; cases hc''
    refine ⟨b, hb, ?_⟩
    obtain ⟨m, hm, rfl⟩ := hmem b hb
    have hne := code_ne_empty (hasElem_canon hue)
    have hset := isSet_canon (hvsel m (hsub m hm))
    match hb' : m.canon, hset with
    | .set [], _ => exact absurd (by rw [hb'] at hcode; exact hcode.symm) hne
    | .set (_ :: _), _ => rfl

/-- Values that are each a set written out, one of them with an element, are each `.set l` of an `l`, as `UNION` takes them
apart (`strict1_union`), and the `l` together hold an element. -/
theorem mapM_sets : ∀ {out : List Val}, (∀ m ∈ out, isSet? m = true) →
    ∃ ls : List (List Val), out.mapM (fun m => match m with | .set l => some l | _ => none) = some ls ∧
      ((∃ m ∈ out, hasElem? m = true) → ls.flatten ≠ [])
  | [], _ => ⟨[], rfl, fun ⟨_, h, _⟩ => nomatch h⟩
  | m :: out, hs => by
    obtain ⟨ls, e, hne⟩ := mapM_sets (out := out) fun x hx => hs x (.tail _ hx)
    match m, hs m (.head _) with
    | .set l, _ =>
      refine ⟨l :: ls, by simp [List.mapM_cons, e], ?_⟩
      rintro ⟨m', hm', hm'e⟩
      rcases List.mem_cons.1 hm' with rfl | hm'
      · match l, hm'e with
        | _ :: _, _ => simp
      · rw [List.flatten_cons]
        exact fun h0 => hne ⟨m', hm', hm'e⟩ (List.append_eq_nil_iff.1 h0).2

/-- The two shapes `hasE?` accepts. -/
theorem hasE_cases {e : Expr} (hb : hasE? e = true) :
    (∃ es, e = .op "{}" es ∧ es ≠ []) ∨
      ∃ ss, e = .op "UNION" [.op "{}" ss] ∧ (∃ s ∈ ss, enumE? s = true) ∧ ∀ s ∈ ss, enumE? s = true ∨ emptyE s = true := by
  unfold hasE? at hb
  split at hb
  · rename_i ss
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true] at hb
    exact .inr ⟨ss, rfl, hb.1, hb.2⟩
  · unfold enumE? at hb
    split at hb
    · rename_i es _
      refine .inl ⟨es, rfl, ?_⟩
      rintro rfl
      simp at hb
    · simp at hb

/-- A set literal of at least one element, whatever the elements are. -/
theorem enumE_cases {e : Expr} (hb : enumE? e = true) : ∃ es, e = .op "{}" es ∧ es ≠ [] := by
  unfold enumE? at hb
  split at hb
  · rename_i es
    refine ⟨es, rfl, ?_⟩
    rintro rfl
    simp at hb
  · simp at hb

/-- Where ref evaluates a set literal of at least one element, its value is a set written out with an element, and every
model has a member of what the literal means. -/
theorem enum_rep (h : M.Axioms) (hw : w.defs = Δ) {es : List Expr} (hne : es ≠ [])
    {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ev : (tie Oracle.exec w n).ev σ ρ (.op "{}" es) = .ok v) :
    2 ≤ n ∧ hasElem? v = true ∧ ∃ u, M.holds (M.mem u (M.den ρ' (.op "{}" es) m)) := by
  have hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none := fun o ho => by
    rw [hw]; exact (hr.lookup_core ho).1
  obtain ⟨j, out, rfl, hj, rfl, hout, -, -⟩ := ev_enum hc hne ev
  refine ⟨by omega, ?_, ?_⟩
  · match out, hout with | _ :: _, _ => rfl
  · have ⟨l1, l2⟩ := hr.lookup_core (show "{}" ∈ coreOps by decide)
    rw [den_coreOp (show "{}" ∈ coreOps by decide) l2]
    cases es with
    | nil => exact absurd rfl hne
    | cons e₁ es =>
      exact ⟨_, (holds_mem_enum h).2 (List.mem_map_of_mem (f := fun a => M.den ρ' a m) (List.mem_cons_self))⟩

/-- Where ref evaluates an expression `hasE?` accepts, its value is a set written out with an element, and every model
has a member of what the expression means. -/
theorem hasE_rep (h : M.Axioms) (hw : w.defs = Δ) {e : Expr} (hb : hasE? e = true)
    {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    2 ≤ n ∧ hasElem? v = true ∧ ∃ u, M.holds (M.mem u (M.den ρ' e m)) := by
  rcases hasE_cases hb with ⟨es, rfl, hne⟩ | ⟨ss, rfl, hany, hall⟩
  · exact enum_rep h hw hne hr ev
  · have hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none := fun o ho => by
      rw [hw]; exact (hr.lookup_core ho).1
    obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
    simp only [Ctx.eval] at e5
    have ⟨l1, l2⟩ := hr.lookup_core (show "UNION" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w j).lookup ρ "UNION" = none := by rw [lookup_eq, hw]; exact l1
    rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [.op "{}" ss]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at e5
    obtain ⟨vs, e2, e3⟩ := strictOp_ok e5
    rcases e3 with ⟨h', -⟩ | ⟨vs', e3, e4⟩
    · exact absurd h' (by decide)
    obtain ⟨vin, ein, rfl⟩ := mapM_one e2
    obtain ⟨i, out, rfl, hi, rfl, hout, hev, hmem⟩ := ev_enum hc (let ⟨s, hs, _⟩ := hany; List.ne_nil_of_mem hs) (operand_ok_iff.1 ein)
    have hIH : ∀ s ∈ ss, ∀ x, (tie Oracle.exec w i).ev σ ρ s = .ok x →
        isSet? x = true ∧ (enumE? s = true → hasElem? x = true ∧ ∃ u, M.holds (M.mem u (M.den ρ' s m))) := fun s hs x ex => by
      rcases hall s hs with he | he
      · obtain ⟨es', rfl, hne'⟩ := enumE_cases he
        obtain ⟨-, h1, h2⟩ := enum_rep h hw hne' hr ex
        exact ⟨by match x, h1 with | .set _, _ => rfl, fun _ => ⟨h1, h2⟩⟩
      · obtain rfl := emptyE_eq he
        obtain rfl := ev_empty hc ex
        exact ⟨rfl, fun h' => by simp [enumE?] at h'⟩
    obtain ⟨s, hs, hse⟩ := hany
    obtain ⟨x, ex⟩ := hev s hs
    obtain ⟨es', rfl, hne'⟩ := enumE_cases hse
    obtain ⟨hi2, hx, z, hz⟩ := enum_rep h hw hne' hr ex
    obtain ⟨hset, hsome⟩ := hmem fun s hs x ex => (hIH s hs x ex).1
    have hsome' := hsome hi2 ⟨.op "{}" es', hs, x, ex, hx⟩
    obtain ⟨vf, ef, rfl⟩ := mapM_one e3
    have ef' : (tie Oracle.exec w (i + 1)).force (.set out) = .ok (.set out) := force_set
    rw [ef'] at ef; cases ef
    have e4' : (tie Oracle.exec w (i + 1)).strict1 "UNION" (.set out) = .ok v₀ := by rw [← e4]; unfold Ctx.strict; rfl
    rw [strict1_union] at e4'
    simp only [asSet, pure, Except.pure, bind, Except.bind] at e4'
    split at e4'
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e4'
    obtain ⟨ls, hls, hfl0⟩ := mapM_sets hset
    split at e4'
    · rename_i ls' hm
      have hls' : ls' = ls := Option.some.inj (hm.symm.trans hls)
      subst hls'
      have hfl : ls'.flatten ≠ [] := hfl0 hsome'
      obtain ⟨out2, rfl, hne2, -⟩ := mkSet_ne hfl e4'
      obtain ⟨out', hc', hne', -⟩ := canon_set_ne hne2
      rw [hc']
      refine ⟨by omega, by match out', hne' with | _ :: _, _ => rfl, ?_⟩
      rw [den_coreOp (show "UNION" ∈ coreOps by decide) l2]
      have ⟨l3, l4⟩ := hr.lookup_core (show "{}" ∈ coreOps by decide)
      refine ⟨z, ?_⟩
      show M.holds (M.mem z (M.UNION (M.den ρ' (.op "{}" ss) m)))
      rw [den_coreOp (show "{}" ∈ coreOps by decide) l4, holds_mem_UNION h]
      exact ⟨_, (holds_mem_enum h).2 (List.mem_map_of_mem (f := fun a => M.den ρ' a m) hs), hz⟩
    · rename_i hm
      exact absurd (hm.symm.trans hls) (by simp)

/-- A value of ref's an `LRep` stands for is not enumerated by `force`. -/
theorem LRep.force {K d : _root_.Nat} {v : Val} {F : U} (rf : LRep M ι w K d v F) (c : Ctx) : c.force v = pure v := by
  cases rf with
  | ground rf => exact force_ground c rf.1
  | lazySet hs r => exact r.force c
  | lazyFcn => simp [Ctx.force]

/-- A value standing for a set is an `LRep` one level up. -/
theorem LRep.of_setRep {K d : _root_.Nat} {v : Val} {S : U} (r : SetRep M ι w K v S) : LRep M ι w K (d + 1) v S := by
  rcases r with r | ⟨⟨L, rfl⟩, hs, hm, hi⟩
  · exact .ground r
  · exact .lazySet (d := d) hs (.inr ⟨⟨L, rfl⟩, hs, hm, hi⟩)

omit M in
/-- ref's `a \in f` of a function kept unevaluated is not an answer. -/
theorem mem_lazyFcn_false {k : _root_.Nat} {a : Val} {r : Bool} {L : Lazy} {x : _root_.String} {e : Expr} {ρ : Env} {σ : St} :
    (tie Oracle.exec w k).mem a (.lazy (.fcn (.lazy L) x e ρ σ)) ≠ .ok r := by
  intro e'
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e'
  | succ j =>
    change (tie Oracle.exec w j).member a (.lazy (.fcn (.lazy L) x e ρ σ)) = .ok r at e'
    simp [Ctx.member, Oracle.exec, undef, throw, throwThe, MonadExceptOf.throw] at e'

/-- A value of ref's an `LRep` stands for is as `\in` asks of it. -/
theorem LRep.memRep (h : M.Axioms) (hι : M.Fresh ι) {K d : _root_.Nat} {v : Val} {u : U} (r : LRep M ι w K d v u) :
    MemRep M ι w K v u := by
  cases r with
  | ground r => exact memRep_of_rep h hι r
  | lazySet hs r => exact r.memRep h hι
  | lazyFcn hF L x e ρ σ hx hk hS hA => exact fun n _ a r _ _ e' => absurd e' mem_lazyFcn_false

/-- An argument `a` of a call, which the operator called reads as `k`, in the caller's environment: `0`, of the fragment and
no operator; else no `LAMBDA`, a name bound to an expression (a definition of `Ls`), and where ref evaluates it, at any
state, an `LRep` of depth `k - 1`. -/
def ArgLRep (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) (K N : _root_.Nat)
    (O R : List _root_.String) (ρ : Env) (ρ' : Scope U) (a : Expr) (k : _root_.Nat) : Prop :=
  (k = 0 → Core θ O R a ∧ opArgLike O a = false) ∧
  (k ≠ 0 → (∀ g, a = .name g → ∃ d' ρ₀ e, (ρ.lookup g <|> Δ.lookup g) = some (.expr d' ρ₀) ∧ ρ'.lookup g = some (.exp e)) ∧
    (∀ ps b, a ≠ .lambda ps b) ∧
    ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ a = .ok v → LRep M ι w K (k - 1) v (M.den ρ' a m))

/-- Each operator of `Os`, called where its arguments are as `ArgLRep` has them, in an environment where no local binding
hides it and `Δ₀` is the module's scope, has a value that is an `LRep` of the depth `Os` gives, whatever the caller. -/
def OpsLRep (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) (N : _root_.Nat) (Δ₀ : Scope U)
    (Os : List OpL) : Prop :=
  ∀ q ∈ Os, ∀ (K n : _root_.Nat) (σ : St) (m : Moment U) (O R : List _root_.String) (ρ : Env) (ρ' : Scope U) (args : List Expr),
    EnvRep M ι θ Δ w N O R ρ ρ' → ρ.lookup q.1 = none → ρ'.lookup q.1 = Δ₀.lookup q.1 →
    args.length = q.2.1.length → (∀ p ∈ args.zip q.2.1, ArgLRep M ι θ Δ w K N O R ρ ρ' p.1 p.2) →
    n ≤ K → K ≤ N → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.op q.1 args) = .ok v →
    LRep M ι w K q.2.2 v (M.den ρ' (.op q.1 args) m)

/-- What the walk keeps of an environment `ρ` (`ρ'`): no local binding hides an operator of `Os`, which `ρ'` reads as
the module's scope `Δ₀` does, and each definition of `Ls` is an expression there. -/
def CallInv (M : Model U) (Δ : Env) (Ls : List (_root_.String × _root_.Nat)) (Os : List OpL) (ρ : Env) (ρ' : Scope U)
    (Δ₀ : Scope U) : Prop :=
  (∀ q ∈ Os, ρ.lookup q.1 = none ∧ ρ'.lookup q.1 = Δ₀.lookup q.1) ∧
  (∀ p ∈ Ls, ∃ d' ρ₀ e, (ρ.lookup p.1 <|> Δ.lookup p.1) = some (.expr d' ρ₀) ∧ ρ'.lookup p.1 = some (.exp e))

/-- The parameters of an operator that are not of the fragment (a depth `k` of `1` or more), each with the depth `k - 1` it is read at. -/
def lazyPs : List _root_.String → List _root_.Nat → List (_root_.String × _root_.Nat)
  | p :: ps, k :: ds => if k = 0 then lazyPs ps ds else (p, k - 1) :: lazyPs ps ds
  | _, _ => []

theorem lazyPs_lt : ∀ {ps : List _root_.String} {ds : List _root_.Nat}, (∀ k ∈ ds, k < 500) → ∀ {p}, p ∈ lazyPs ps ds → p.2 < 500
  | [], _, _, _, h => by simp [lazyPs] at h
  | _ :: _, [], _, _, h => by simp [lazyPs] at h
  | q :: ps, k :: ds, hd, p, h => by
    simp only [lazyPs] at h
    split at h
    · exact lazyPs_lt (fun k' hk' => hd k' (.tail _ hk')) h
    · rcases List.mem_cons.1 h with rfl | h
      · have := hd k (.head _); simp only; omega
      · exact lazyPs_lt (fun k' hk' => hd k' (.tail _ hk')) h

/-- Whether `q`, an operator of the module `defs`, reads as `q` says, given the operators `Os` its body
may call: its body is one `lazyE?` reads at the depth of its value, where each parameter that is not of the fragment is a
definition of the depth it is read at, and of `R`, as `LET` binds one. -/
def opL? (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) (Os : List OpL) (q : OpL) : Bool :=
  match defs.lookup q.1 with
  | some (ps, body) => !ps.isEmpty && ps.length == q.2.1.length && decide ps.Nodup && q.2.1.all (· < 500) &&
      lazyE? θ O ((lazyPs ps q.2.1).map (·.1) ++ R) (lazyPs ps q.2.1 ++ Ls) Os q.2.2 body
  | none => false

/-- Whether each operator of `Os` is as `opL?` has it, given those after it, and is not recursive. -/
def opsL? (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) : List OpL → Bool
  | [] => true
  | q :: rest => opL? θ O R defs Ls rest q && !θ.recursive q.1 && opsL? θ O R defs Ls rest

/-- Every list of `n` codes of `0` (an argument of the fragment) or `k + 1` (an argument read at depth `k`, of `0`, `1` or `2`). -/
def depthsFor : _root_.Nat → List (List _root_.Nat)
  | 0 => [[]]
  | n + 1 => (depthsFor n).flatMap fun t => [0, 1, 2, 3].map (· :: t)

/-- The names an expression needs of the module: those it mentions, and those the definitions of such names mention in
turn, a definition mentioning only those before it. -/
def neededBy (defs : List (_root_.String × List _root_.String × Expr)) (a : Expr) : List _root_.String :=
  defs.reverse.foldl (fun ns q => if ns.contains q.1 then namesIn q.2.2 ++ ns else ns) (namesIn a)

/-- The readings of the operator `q` of up to three parameters that `opL?` accepts, after those of `Os`, if the expression
needs it and it is not recursive. -/
def addOps (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) (needed : List _root_.String) (Os : List OpL)
    (q : _root_.String × List _root_.String × Expr) : List OpL :=
  if q.2.1.length ≤ 3 && needed.contains q.1 && !θ.recursive q.1 then
    ((depthsFor q.2.1.length).flatMap fun ds => [0, 1, 2].map fun rd => (q.1, ds, rd)).foldl
      (fun acc c => if opL? θ O R defs Ls acc c then c :: acc else acc) Os
  else Os

/-- The operators of the module that `a` needs, each as its body reads them: in the order of the definitions, each
reading `opL?` accepts of those before it. -/
def lazyOps (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) (a : Expr) : List OpL :=
  defs.foldl (addOps θ O R defs Ls (neededBy defs a)) []

theorem opsL?_lazyOps (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) (a : Expr) : opsL? θ O R defs Ls (lazyOps θ O R defs Ls a) = true := by
  have step : ∀ (cs : List OpL), (∀ c ∈ cs, (!θ.recursive c.1) = true) → ∀ (acc : List OpL), opsL? θ O R defs Ls acc = true →
      opsL? θ O R defs Ls (cs.foldl (fun acc c => if opL? θ O R defs Ls acc c then c :: acc else acc) acc) = true := by
    intro cs
    induction cs with
    | nil => exact fun _ acc h => h
    | cons c cs ih =>
      intro hr acc h
      rw [List.foldl_cons]
      apply ih fun c' hc' => hr c' (.tail _ hc')
      split
      · rename_i hc; simp only [opsL?, hc, hr c (.head _), h, Bool.and_self]
      · exact h
  have outer : ∀ (qs : List (_root_.String × List _root_.String × Expr)) (acc : List OpL), opsL? θ O R defs Ls acc = true →
      opsL? θ O R defs Ls (qs.foldl (addOps θ O R defs Ls (neededBy defs a)) acc) = true := by
    intro qs
    induction qs with
    | nil => exact fun acc h => h
    | cons q qs ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      unfold addOps
      split
      · rename_i hq
        simp only [Bool.and_eq_true] at hq
        refine step _ (fun c hc => ?_) _ h
        obtain ⟨ds, -, hc'⟩ := List.mem_flatMap.1 hc
        obtain ⟨rd, -, rfl⟩ := List.mem_map.1 hc'
        exact hq.2
      · exact h
  exact outer defs [] rfl

/-- An argument that is no operator, read at a depth of at least `1`: ref passes it as an expression, `den` as that
expression's meaning. -/
theorem arg_lazy {O' w n} (hw : w.defs = Δ) {ρ : Env} {ρ' : Scope U} {a : Expr}
    (hn : ∀ g, a = .name g → ∃ d' ρ₀ e, (ρ.lookup g <|> Δ.lookup g) = some (.expr d' ρ₀) ∧ ρ'.lookup g = some (.exp e))
    (hl : ∀ ps b, a ≠ .lambda ps b) :
    (tie O' w n).arg ρ a = .expr a ρ ∧ ∀ args, M.denArgs ρ' (a :: args) = .exp (M.den ρ' a) :: M.denArgs ρ' args := by
  cases a with
  | name g =>
    obtain ⟨d', ρ₀, e, h1, h2⟩ := hn g rfl
    exact ⟨arg_name_expr hw h1 (by intros; nofun), fun args => denArgs_cons_name_exp h2 args⟩
  | lambda ps b => exact absurd rfl (hl ps b)
  | _ => exact ⟨by simp [Ctx.arg], fun args => by simp [denArgs]⟩

theorem lazyPs_mem : ∀ {ps : List _root_.String} {ds : List _root_.Nat} {t : _root_.String × _root_.Nat},
    t ∈ lazyPs ps ds → t.1 ∈ ps
  | p :: ps, k :: ds, t, h => by
    unfold lazyPs at h
    split at h
    · exact .tail _ (lazyPs_mem h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (lazyPs_mem h)
  | [], _, _, h => by simp [lazyPs] at h
  | _ :: _, [], _, h => by simp [lazyPs] at h

/-- A call's parameters bound to its arguments as ref binds them and `den` does, in the module's scope `Δ₀` (`hb`): an
argument read at depth `0` is an expression of the fragment, one read at a greater depth is a definition `EnvRep` knows
nothing of (`hide`), and an `LRep` where ref evaluates it. -/
theorem callEnv (hw : w.defs = Δ) {K N n : _root_.Nat} {Om Rm : List _root_.String} {Δ₀ : Scope U}
    (hb : EnvRep M ι θ Δ w N Om Rm [] Δ₀) {O R : List _root_.String} {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
    ∀ (ps : List _root_.String) (ds : List _root_.Nat) (args : List Expr), ps.Nodup → ps.length = ds.length →
      args.length = ds.length → (∀ p ∈ ps, p ∉ reserved ∧ p ∉ Om ∧ p ∉ Rm) →
      (∀ p ∈ args.zip ds, ArgLRep M ι θ Δ w K N O R ρ ρ' p.1 p.2) →
      EnvRep M ι θ Δ w N Om ((lazyPs ps ds).map (·.1) ++ Rm) (ps.zip (args.map ((tie Oracle.exec w n).arg ρ)) ++ [])
        (M.bindParams ps (M.denArgs ρ' args) ++ Δ₀) ∧
      (∀ x, x ∉ ps → (ps.zip (args.map ((tie Oracle.exec w n).arg ρ)) ++ []).lookup x = none ∧
        (M.bindParams ps (M.denArgs ρ' args) ++ Δ₀).lookup x = Δ₀.lookup x) ∧
      (∀ p ∈ lazyPs ps ds, ∃ a, (ps.zip (args.map ((tie Oracle.exec w n).arg ρ)) ++ []).lookup p.1 = some (.expr a ρ) ∧
        (M.bindParams ps (M.denArgs ρ' args) ++ Δ₀).lookup p.1 = some (.exp (M.den ρ' a)) ∧
        ArgLRep M ι θ Δ w K N O R ρ ρ' a (p.2 + 1)) := by
  intro ps
  induction ps with
  | nil =>
    intro ds args _ hl1 hl2 _ _
    obtain rfl : ds = [] := List.length_eq_zero_iff.1 hl1.symm
    obtain rfl : args = [] := List.length_eq_zero_iff.1 hl2
    exact ⟨by simpa [lazyPs, bindParams, denArgs] using hb, fun x _ => by simp [bindParams, denArgs], by simp [lazyPs]⟩
  | cons p ps ih =>
    intro ds args hnd hl1 hl2 hp ha
    obtain ⟨d, ds, rfl⟩ : ∃ d ds', ds = d :: ds' := by
      cases ds with
      | nil => simp at hl1
      | cons d ds => exact ⟨d, ds, rfl⟩
    obtain ⟨a, args, rfl⟩ : ∃ a args', args = a :: args' := by
      cases args with
      | nil => simp at hl2
      | cons a args => exact ⟨a, args, rfl⟩
    obtain ⟨hpn, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hrt, hlk, hlz⟩ := ih ds args hnd' (by simpa using hl1) (by simpa using hl2)
      (fun q hq => hp q (.tail _ hq)) (fun t ht => ha t (.tail _ ht))
    have hA := ha (a, d) (List.mem_cons_self ..)
    obtain ⟨hp0, hpO, hpR⟩ := hp p (.head _)
    have lazy_mem : ∀ t ∈ lazyPs ps ds, t.1 ∈ ps := fun t ht => lazyPs_mem ht
    have hpR' : p ∉ (lazyPs ps ds).map (·.1) ++ Rm := fun hm => by
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm; exact hpn (lazy_mem t ht)
      · exact hpR hm
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append]
    by_cases hd : d = 0
    · subst hd
      obtain ⟨hc, hl⟩ := hA.1 rfl
      rw [arg_expr' (O' := Oracle.exec) (n := n) hw hr (fun _ _ _ => hc) hl, denArgs_cons' hr (fun _ _ _ => hc) hl args,
        bindParams_cons_exp]
      have hz : lazyPs (p :: ps) (0 :: ds) = lazyPs ps ds := by simp [lazyPs]
      rw [hz]
      refine ⟨.expr hp0 hpR' hc hr hrt, fun x hx => ?_, fun t ht => ?_⟩
      · have hne : (x == p) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; exact hx (List.mem_cons_self ..)
        have := hlk x (fun h => hx (.tail _ h))
        simpa [List.lookup, hne] using this
      · obtain ⟨a', h1, h2, h3⟩ := hlz t ht
        have hne : (t.1 == p) = false := by rw [beq_eq_false_iff_ne]; intro h; exact hpn (h ▸ lazy_mem t ht)
        exact ⟨a', by simpa [List.lookup, hne] using h1, by simpa [List.lookup, hne] using h2, h3⟩
    · obtain ⟨hnm, hlam, -⟩ := hA.2 hd
      obtain ⟨e1, e2⟩ := arg_lazy (O' := Oracle.exec) (n := n) hw hnm hlam
      rw [e1, e2 args, bindParams_cons_exp]
      have hz : lazyPs (p :: ps) (d :: ds) = (p, d - 1) :: lazyPs ps ds := by simp [lazyPs, hd]
      rw [hz]
      refine ⟨?_, fun x hx => ?_, fun t ht => ?_⟩
      · exact .hide (x := p) (d := a) (ρ₀ := ρ) (u := M.den ρ' a) hp0 hpO hrt
      · have hne : (x == p) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; exact hx (List.mem_cons_self ..)
        have := hlk x (fun h => hx (.tail _ h))
        simpa [List.lookup, hne] using this
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨a, by simp [List.lookup], by simp [List.lookup], by rw [show d - 1 + 1 = d by omega]; exact hA⟩
        · obtain ⟨a', h1, h2, h3⟩ := hlz t ht
          have hne : (t.1 == p) = false := by rw [beq_eq_false_iff_ne]; intro h; exact hpn (h ▸ lazy_mem t ht)
          exact ⟨a', by simpa [List.lookup, hne] using h1, by simpa [List.lookup, hne] using h2, h3⟩

/-- A record ref has written out, `[a1 |-> e1, ..., an |-> en]`, whose fields are each an `LRep` of depth `d`. -/
theorem record_krep (h : M.Axioms) (hι : M.Fresh ι) {d K : _root_.Nat} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U}
    {fs : List (_root_.String × Expr)} {j : _root_.Nat}
    (rb : ∀ fe ∈ fs, ∀ vb, (tie Oracle.exec w j).ev σ ρ fe.2 = .ok vb → LRep M ι w K d vb (M.den ρ' fe.2 m))
    {v₁ : Val} (e5' : (tie Oracle.exec w j).eval σ ρ (.record fs) = .ok v₁) :
    KRep M ι w K d v₁ (M.den ρ' (.record fs) m) := by
  simp only [Ctx.eval] at e5'
  obtain ⟨g, eg, e6⟩ := bind_ok e5'
  obtain ⟨vs', evs, rfl⟩ := mapM_keyed (k := fun (fe : _root_.String × Expr) => Val.str fe.1)
    (f := fun fe => part ((tie Oracle.exec w j).ev σ ρ fe.2)) eg
  obtain ⟨hlen, hget⟩ := mapM_getElem evs
  have hk : ∀ p ∈ (fs.map fun fe => Val.str fe.1).zip vs', Ground p.1 ∧ M.Wf ι p.1 := fun p hp => by
    obtain ⟨f, -, e⟩ := List.mem_map.1 (List.of_mem_zip hp).1
    rw [← e]; exact ⟨.str _, by rw [Wf] <;> simp⟩
  have nd := mkFcn_nodup h hι rfl hk e6
  obtain rfl := mkFcn_fcn e6
  have hkeys : (((fs.map fun fe => Val.str fe.1).zip vs').map fun p => M.ofVal ι p.1) = fs.map fun fe => M.str fe.1 := by
    rw [show (fun p : Val × Val => M.ofVal ι p.1) = M.ofVal ι ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by simp [hlen])]
    simp
  have nd' := nd
  rw [hkeys] at nd'
  refine ⟨_, rfl, hk, ?_, ?_, fun p hp => ?_⟩
  · simp only [den]; exact h.fcnIsAFcn _ _
  · simp only [den]; rw [DOMAIN_Fcn h, hkeys]
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi' : i < fs.length := by simpa [hlen] using hi
    simp only [List.getElem_zip, List.getElem_map, ofVal_str]
    simp only [den]
    rw [record_fapply h nd' hi']
    exact rb _ (List.getElem_mem hi') _ (soft_ok (hget i hi'))

section Walk
variable {Δ : Env} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hw hv hE

/-- Where ref evaluates an element `lazyBL?` reads at depth `d` below `500`, its value is an `LRep` of depth `d`. -/
theorem lazyBL_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {d n K N : _root_.Nat}
    (hd : d < 500) {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hD : ∀ p ∈ Ls, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.name p.1) = .ok v →
      DRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    {e : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (hl : lazyBL? θ O R Ls d e = true)
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : LRep M ι w K d v (M.den ρ' e m) := by
  simp only [lazyBL?, Bool.or_eq_true] at hl
  rcases hl with hb | hl
  · exact lazyB_rep hw hv hE h hι d n K N hs hr hnK hKN hb ev
  · cases e <;> simp only [Bool.false_eq_true] at hl
    rename_i x
    obtain ⟨p, hp, hx⟩ := List.any_eq_true.1 hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact (hD p hp n σ m hnK hs v ev).1 hd

/-- A tuple ref has written out, `<<e1, ..., en>>`, whose elements are each an `LRep` of depth `d`. -/
theorem tuple_krep (h : M.Axioms) (hι : M.Fresh ι) {d K N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U}
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {bs : List Expr} {j : _root_.Nat}
    (rb : ∀ b ∈ bs, ∀ vb, (tie Oracle.exec w j).ev σ ρ b = .ok vb → LRep M ι w K d vb (M.den ρ' b m))
    {v₁ : Val} (e5' : (tie Oracle.exec w j).eval σ ρ (.op "<<>>" bs) = .ok v₁) :
    KRep M ι w K d v₁ (M.den ρ' (.op "<<>>" bs) m) := by
  have ⟨t1, t2⟩ := hr.lookup_core (show "<<>>" ∈ coreOps by decide)
  have hlt : (tie Oracle.exec w j).lookup ρ "<<>>" = none := by rw [lookup_eq, hw, t1]
  simp only [Ctx.eval] at e5'
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := bs) hlt (by decide) with
    e1' | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1'] at e5'
  obtain ⟨vs', e6, e7⟩ := strictOp_vals (by decide) e5' fun b hb vb eb => (rb b hb vb eb).force _
  have er : v₁ = Manyanlib.Ref.tuple vs' := by
    unfold Ctx.strict at e7; simp only [pure, Except.pure] at e7; exact (Except.ok.inj e7).symm
  subst er
  obtain ⟨hlen, hget⟩ := mapM_getElem e6
  have hden : M.den ρ' (.op "<<>>" bs) m = M.tuple (bs.map fun b => M.den ρ' b m) := by
    rw [den_coreOp (show "<<>>" ∈ coreOps by decide) t2]; rfl
  rw [hden]
  unfold Manyanlib.Ref.tuple
  refine ⟨_, rfl, fun p hp => ?_, ?_, ?_, fun p hp => ?_⟩
  · obtain ⟨i, -, e⟩ := List.mem_map.1 (List.of_mem_zip hp).1
    rw [← e]; exact ⟨(rep_int (M := M) (ι := ι) _).1, (rep_int (M := M) (ι := ι) _).2.1⟩
  · rw [tuple_eq h]; unfold seqOf; exact h.fcnIsAFcn _ _
  · rw [tuple_eq h, seqOf, DOMAIN_Fcn h, map_fst_zip' _ (by simp), List.map_map, ← enum_seqDom h, List.length_map, hlen]
    congr 2; funext i; simp
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi' : i < vs'.length := by simpa using hi
    have hib : i < bs.length := hlen ▸ hi'
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, ofVal_int]
    show LRep M ι w K d vs'[i] (M.fapply (M.tuple (bs.map fun b => M.den ρ' b m)) (M.ofInt ((i + 1 : _root_.Nat) : _root_.Int)))
    rw [tuple_eq h, show (((i + 1 : _root_.Nat) : _root_.Int)) = (i : _root_.Int) + 1 by omega, seqOf_apply h (by simpa using hib)]
    simp only [List.getElem_map]
    exact rb bs[i] (List.getElem_mem hib) vs'[i] (hget i hib)

/-- `<<e1, ..., en>>[a]` of what `tupleAt?` reads: ref's value is the element at `a`, an `LRep` of depth `d`. -/
theorem lazyE_tuple_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {d n K N : _root_.Nat}
    (hd : d < 500) {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hD : ∀ p ∈ Ls, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.name p.1) = .ok v →
      DRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    {f a : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (ht : tupleAt? θ O R Ls d f a = true)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "app" [f, a]) = .ok v) : LRep M ι w K d v (M.den ρ' (.op "app" [f, a]) m) := by
  obtain ⟨bs, rfl⟩ : ∃ bs, f = .op "<<>>" bs := by
    unfold tupleAt? at ht; split at ht <;> simp_all
  simp only [tupleAt?, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨cbs, ca⟩ := ht
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine LRep.canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
  have ⟨t1, t2⟩ := hr.lookup_core (show "<<>>" ∈ coreOps by decide)
  have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [.op "<<>>" bs, a]) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_app e5
  obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
  have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
  have ra := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ca) ea
  simp only [List.map_cons, List.map_nil]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
    | succ j' => exact ⟨j', rfl⟩
  change Val.canon <$> (tie Oracle.exec w j').eval σ ρ (.op "<<>>" bs) = .ok vf at ef
  rcases e5' : (tie Oracle.exec w j').eval σ ρ (.op "<<>>" bs) with _ | v₁
  · rw [e5'] at ef; cases ef
  rw [e5'] at ef; cases ef
  exact KRep.app h hι (KRep.canon h (tuple_krep hw hv hE h hι hr (d := d) (K := K) (j := j') (σ := σ) (m := m) (bs := bs)
    (fun b hb vb eb => lazyBL_rep hw hv hE h hι hd hs hr hD (by omega) hKN (cbs b hb) eb) e5')) ra e4

/-- `[a1 |-> e1, ..., an |-> en][a]` of what `recordAt?` reads: ref's value is the field at `a`, an `LRep` of depth `d`. -/
theorem lazyE_record_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {d n K N : _root_.Nat}
    (hd : d < 500) {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hD : ∀ p ∈ Ls, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.name p.1) = .ok v →
      DRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    {f a : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (ht : recordAt? θ O R Ls d f a = true)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "app" [f, a]) = .ok v) : LRep M ι w K d v (M.den ρ' (.op "app" [f, a]) m) := by
  obtain ⟨fs, rfl⟩ : ∃ fs, f = .record fs := by
    unfold recordAt? at ht; split at ht <;> simp_all
  simp only [recordAt?, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨cfs, ca⟩ := ht
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine LRep.canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
  have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [.record fs, a]) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_app e5
  obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
  have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
  have ra := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ca) ea
  simp only [List.map_cons, List.map_nil]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
    | succ j' => exact ⟨j', rfl⟩
  change Val.canon <$> (tie Oracle.exec w j').eval σ ρ (.record fs) = .ok vf at ef
  rcases e5' : (tie Oracle.exec w j').eval σ ρ (.record fs) with _ | v₁
  · rw [e5'] at ef; cases ef
  rw [e5'] at ef; cases ef
  exact KRep.app h hι (KRep.canon h (record_krep h hι (d := d) (K := K) (j := j') (σ := σ) (m := m) (ρ := ρ) (ρ' := ρ') (fs := fs)
    (fun fe hfe vb eb => lazyBL_rep hw hv hE h hι hd hs hr hD (by omega) hKN (cfs fe hfe) eb) e5')) ra e4

/-- `[x \in S |-> e][a]` of what `fcnAt?` reads: ref's value is the function's at `a`, an `LRep` of depth `d`. -/
theorem lazyE_fcnat_rep (h : M.Axioms) (hι : M.Fresh ι) {d n K N : _root_.Nat} {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {f a : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (ht : fcnAt? θ O R d f a = true)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "app" [f, a]) = .ok v) : LRep M ι w K d v (M.den ρ' (.op "app" [f, a]) m) := by
  obtain ⟨x, s, b, rfl⟩ : ∃ x s b, f = .bind .fcn x s b := by
    unfold fcnAt? at ht; split at ht <;> simp_all
  simp only [fcnAt?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
  obtain ⟨⟨⟨⟨cs, hx⟩, hxR⟩, hb⟩, ca⟩ := ht
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine LRep.canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
  have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [.bind .fcn x s b, a]) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_app e5
  obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
  have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
  have ra := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ca) ea
  simp only [List.map_cons, List.map_nil]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
    | succ j' => exact ⟨j', rfl⟩
  change Val.canon <$> (tie Oracle.exec w j').eval σ ρ (.bind .fcn x s b) = .ok vf at ef
  rcases e5' : (tie Oracle.exec w j').eval σ ρ (.bind .fcn x s b) with _ | v₁
  · rw [e5'] at ef; cases ef
  rw [e5'] at ef; cases ef
  simp only [Ctx.eval] at e5'
  obtain ⟨S, eS, e6⟩ := bind_ok e5'
  obtain ⟨S₀, es, ef⟩ := bind_ok eS
  have rS := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound cs) es
  rw [force_ground _ rS.1] at ef; cases ef
  obtain ⟨gS, wS, eS'⟩ := rS
  cases gS with
  | @set l gl =>
    have hl' : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩
    unfold Ctx.binder at e6
    simp only at e6
    obtain ⟨g, eg, e7⟩ := bind_ok e6
    obtain ⟨hk, hv'⟩ := mapM_pair eg
    obtain rfl := mkFcn_fcn e7
    have hkg : ∀ p ∈ g, p.1 ∈ l := fun p hp => hk ▸ List.mem_map_of_mem hp
    refine app_keyed_lrep h hι (fun p hp => hl' _ (hkg p hp)) (fun p hp => ?_) ra e4
    simp only [den]
    rw [Fcn_apply h (by rw [eS', ofVal_set, holds_mem_enum h]; exact List.mem_map_of_mem (hkg p hp))]
    exact lazyB_rep hw hv hE h hι d j' K N hs (.val hx hxR ⟨(hl' _ (hkg p hp)).1, (hl' _ (hkg p hp)).2, rfl⟩ hr) (by omega) hKN hb
      (soft_ok (hv' p hp))
  | _ =>
    simp [Ctx.binder, Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e6

omit hw hv hE in
/-- A record or a tuple ref has written out is not enumerated by `force`. -/
theorem KRep.force {K d : _root_.Nat} {v : Val} {F : U} (r : KRep M ι w K d v F) (c : Ctx) : c.force v = pure v := by
  obtain ⟨g, rfl, -⟩ := r
  simp [Ctx.force]

/-- Where ref evaluates a record or a tuple `kOp?` reads at depth `k` below `500`, its value is a `KRep` of depth `k`. -/
theorem kOp_krep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {k n K N : _root_.Nat}
    (hk : k < 500) {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hD : ∀ p ∈ Ls, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.name p.1) = .ok v →
      DRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    {e : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (hl : kOp? θ O R Ls k e = true)
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : KRep M ι w K k v (M.den ρ' e m) := by
  simp only [kOp?, Bool.or_eq_true] at hl
  rcases hl with hl | hl
  · cases e <;> simp only [Bool.false_eq_true] at hl
    rename_i x
    obtain ⟨p, hp, hx⟩ := List.any_eq_true.1 hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, hx2⟩ := hx
    have := (hD p hp n σ m hnK hs v ev).2 (by omega)
    rwa [hx2, show 1000 + k - 1000 = k by omega] at this
  · obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
    refine KRep.canon h ?_
    cases e with
    | record fs =>
      simp only [keyShape?, List.all_eq_true] at hl
      exact record_krep h hι (d := k) (K := K) (j := j) (σ := σ) (m := m) (ρ := ρ) (fs := fs)
        (fun fe hfe vb eb => lazyBL_rep hw hv hE h hι hk hs hr hD (by omega) hKN (hl fe hfe) eb) e5
    | op o args =>
      by_cases ho : o = "<<>>"
      · subst ho
        simp only [keyShape?, List.all_eq_true] at hl
        exact tuple_krep hw hv hE h hι hr (d := k) (K := K) (j := j) (σ := σ) (m := m) (bs := args)
          (fun b hb vb eb => lazyBL_rep hw hv hE h hι hk hs hr hD (by omega) hKN (hl b hb) eb) e5
      · simp [keyShape?, ho] at hl
    | _ => simp [keyShape?] at hl

/-- Where ref evaluates a function `keyedF?` reads, a record or a tuple the module defines or an `EXCEPT` of one, its value is a `KRep`. -/
theorem keyedF_krep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {d n K N : _root_.Nat}
    {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hD : ∀ p ∈ Ls, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.name p.1) = .ok v →
      DRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    {f : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (hf : keyedF? θ O R Ls d f = true)
    (ev : (tie Oracle.exec w n).ev σ ρ f = .ok v) : KRep M ι w K d v (M.den ρ' f m) := by
  have byName : ∀ (x : _root_.String) (n : _root_.Nat) (v : Val), n ≤ K → (Ls.any fun p => p.1 == x && p.2 == 1000 + d) = true →
      (tie Oracle.exec w n).ev σ ρ (.name x) = .ok v → KRep M ι w K d v (M.den ρ' (.name x) m) := by
    intro x n v hn hx ev
    obtain ⟨p, hp, hx⟩ := List.any_eq_true.1 hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, hp2⟩ := hx
    have := (hD p hp n σ m hn hs v ev).2 (by omega)
    rwa [hp2, show 1000 + d - 1000 = d by omega] at this
  cases f with
  | name x => exact byName x n v hnK hf ev
  | except g us =>
    cases g with
    | name x =>
      obtain ⟨k, e, rfl⟩ : ∃ k e, us = [([k], e)] := by
        rcases us with _ | ⟨⟨path, e⟩, _ | ⟨_, _⟩⟩ <;> try simp [keyedF?] at hf
        rcases path with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> try simp [keyedF?] at hf
        exact ⟨k, e, rfl⟩
      simp only [keyedF?, Bool.and_eq_true, Bool.not_eq_true'] at hf
      obtain ⟨⟨⟨hx, hk⟩, he⟩, hO⟩ := hf
      obtain ⟨j, v₁, rfl, e5, rfl⟩ := ev_eval ev
      refine KRep.canon h ?_
      simp only [Ctx.eval] at e5
      obtain ⟨F, eF, ev'⟩ := bind_ok e5
      obtain ⟨F₀, eF₀, ef⟩ := bind_ok eF
      have rF := byName x j F₀ (by omega) hx eF₀
      rw [rF.force] at ef; cases ef
      rw [List.foldlM_cons] at ev'
      obtain ⟨F', e1, ev'⟩ := bind_ok ev'
      obtain ⟨ks, eks, e1⟩ := bind_ok e1
      obtain ⟨vk, ek, rfl⟩ := mapM_one eks
      simp only [List.foldlM_nil] at ev'
      cases ev'
      have rk := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound hk) ek
      have hE0 : ∀ (old : Val) (u : U) (r : Val), part ((tie Oracle.exec w j).ev σ (("@", .val old) :: ρ) e) = .ok r →
          Rep M ι r (M.den (("@", .exp fun _ => u) :: ρ') e m) := fun old u r er => by
        have hxr : "@" ∉ reserved := by decide
        have hOa : "@" ∉ O := by simpa using hO
        have hr' := EnvRep.hideVal (x := "@") (v := old) (u := fun _ => u) hxr hOa hr
        exact ev_sound h hι hw hv hE hs hr' (by omega) (core?_sound he) (soft_ok er)
      have hrel : M.den ρ' (.except (.name x) [([k], e)]) m =
          M.update (M.den ρ' (.name x) m) [M.ofVal ι vk] (fun old => M.den (("@", .exp fun _ => old) :: ρ') e m) := by
        simp only [den, denUpdates_eq, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, rk.2.2]
      rw [hrel]
      exact KRep.update h hι (n := j) (E := fun old => M.den (("@", .exp fun _ => old) :: ρ') e m) hE0 rk.1 rk.2.1 rF e1
    | _ => simp [keyedF?] at hf
  | _ => simp [keyedF?] at hf

/-- `f[a]` of what `keyedAt?` reads, `f` a record or a tuple the module defines, or an `EXCEPT` of one: ref's value is the element at
`a`, an `LRep` of depth `d`. -/
theorem lazyE_keyed_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {d n K N : _root_.Nat}
    (hd : d < 500) {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hD : ∀ p ∈ Ls, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.name p.1) = .ok v →
      DRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    {f a : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (ht : keyedAt? θ O R Ls d f a = true)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "app" [f, a]) = .ok v) : LRep M ι w K d v (M.den ρ' (.op "app" [f, a]) m) := by
  simp only [keyedAt?, Bool.and_eq_true] at ht
  obtain ⟨hf, ca⟩ := ht
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine LRep.canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
  have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [f, a]) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_app e5
  obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
  have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
  have ra := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ca) ea
  simp only [List.map_cons, List.map_nil]
  exact KRep.app h hι (keyedF_krep hw hv hE h hι hs hr hD (by omega) hKN hf ef) ra e4

/-- Where ref evaluates an expression `lazyE?` accepts, at depth `n`, its value is an `LRep` of depth `d`, standing
for the expression's meaning, in every model; the definitions it names (`Ls`) are as `hD` has them. -/
theorem lazyE_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {Os : List OpL} :
    ∀ (e : Expr) (d n K N : _root_.Nat) {O R : List _root_.String} {σ : St} {m : Moment U}, StRep M ι σ m →
      ∀ {ρ : Env} {ρ' : Scope U}, EnvRep M ι θ Δ w N O R ρ ρ' →
      (∀ p ∈ Ls, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.name p.1) = .ok v →
        DRep M ι w K p.2 v (M.den ρ' (.name p.1) m)) →
      (Os = [] ∨ ∃ Δ₀, OpsLRep M ι θ Δ w N Δ₀ Os ∧ CallInv M Δ Ls Os ρ ρ' Δ₀) →
      ∀ {v : Val}, n ≤ K → K ≤ N → lazyE? θ O R Ls Os d e = true → (tie Oracle.exec w n).ev σ ρ e = .ok v →
      LRep M ι w K d v (M.den ρ' e m)
  | e, d, n, K, N, O, R, σ, m, hs, ρ, ρ', hr, hD, hI, v, hnK, hKN, hl, ev => by
    rw [lazyE?.eq_def] at hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hl
    obtain ⟨hd5, hl⟩ := hl
    rcases hl with hb | hl
    · exact lazyB_rep hw hv hE h hι d n K N hs hr hnK hKN hb ev
    · revert hl ev
      cases he : e with
      | name x =>
        intro ev hl
        obtain ⟨p, hp, hx⟩ := List.any_eq_true.1 hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact (hD p hp n σ m hnK hs v ev).1 hd5
      | except f us =>
        intro ev hl
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hl
        obtain ⟨hf, hus⟩ := hl
        obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
        refine LRep.canon h ?_
        clear ev
        have ihj : ∀ e' v', core? θ O R e' = true → (tie Oracle.exec w j).ev σ ρ e' = .ok v' →
            Rep M ι v' (M.den ρ' e' m) := fun e' v' ce ev' => ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ce) ev'
        simp only [Ctx.eval] at e5
        obtain ⟨F, eF, ev'⟩ := bind_ok e5
        clear e5
        obtain ⟨F₀, eF₀, ef⟩ := bind_ok eF
        have rF := lazyE_rep h hι f d j K N hs hr hD hI (by omega) hKN hf eF₀
        rw [rF.force] at ef; cases ef
        simp only [den, denUpdates_eq]
        clear eF eF₀ he
        generalize M.den ρ' f m = u at rF
        induction us generalizing F u with
        | nil => cases ev'; exact rF
        | cons q us ihu =>
          rw [List.foldlM_cons] at ev'
          obtain ⟨F', e1, ev'⟩ := bind_ok ev'
          obtain ⟨ks, eks, e1⟩ := bind_ok e1
          have hq := hus q (.head _)
          obtain ⟨⟨hne, hk⟩, hq2⟩ := hq
          have ⟨gk, hk'⟩ := mapM_rep (g := fun k => M.den ρ' k m) (f := (tie Oracle.exec w j).ev σ ρ)
            (fun k hk0 v' e' => ihj k v' (hk k hk0) e') eks
          rcases ks with _ | ⟨k1, ks1⟩
          · exact absurd (List.map_eq_nil_iff.1 hk') hne
          have hpl0 : ∀ o ∈ plainOps, (ρ.lookup o <|> w.defs.lookup o) = none := fun o ho => by
            have hc : o ∈ coreOps := by revert o; decide
            rw [hw]; exact (hr.lookup_op (reserved_of_core hc) (core_not_prelude o hc) (core_ne_self hc)).1
          have hPl : isAt q.2 = false → ∀ old u r, part ((tie Oracle.exec w j).ev σ (("@", .val old) :: ρ) q.2) = .ok r →
              Rep M ι r (M.den (("@", .exp fun _ => u) :: ρ') q.2 m) := fun hat old u r e' => by
            rw [hat, Bool.false_or, Bool.and_eq_true] at hq2
            rw [den_plain hq2.2]
            exact ihj q.2 r hq2.1 (by rw [← plain_ev hpl0 j q.2 hq2.2 σ (old := old)]; exact soft_ok e')
          have hAt : isAt q.2 = true → ∀ old r, part ((tie Oracle.exec w j).ev σ (("@", .val old) :: ρ) q.2) = .ok r →
              r = old.canon := fun hat old r e' => by
            rw [eq_at hat] at e'
            cases j with
            | zero => simp [tie, soft, unknown, throw, throwThe, MonadExceptOf.throw] at e'
            | succ j' =>
              rw [ev_succ] at e'
              simp only [Ctx.eval, lookup_eq, List.lookup, beq_self_eq_true, ↓reduceIte, Option.some_or, Functor.map,
                Except.map] at e'
              cases soft_ok e'; rfl
          have rF' := LRep.update h hι hw (K := K) (n := j) (by omega) hr
            (E := fun old => M.den (("@", .exp fun _ => old) :: ρ') q.2 m)
            (fun old u ro r e' => by
              cases hat : isAt q.2
              · exact hPl hat old u r e'
              · rw [hAt hat old r e', eq_at hat]; simp only [den, List.lookup, beq_self_eq_true, ↓reduceIte]
                exact rep_canon h ro)
            (fun d old u lo r e' => by
              cases hat : isAt q.2
              · exact .ground (hPl hat old u r e')
              · rw [hAt hat old r e', eq_at hat]; simp only [den, List.lookup, beq_self_eq_true, ↓reduceIte]
                exact lo.canon h) d (k1 :: ks1) F F' u gk rF e1
          rw [List.map_cons, List.foldl_cons, List.map_map]
          rw [← hk'] at rF'
          exact ihu (fun q' hq' => hus q' (.tail _ hq')) F' ev' _ rF'
      | op o args =>
        intro ev hl
        simp only [Bool.or_eq_true] at hl
        rcases hl with hcall | hl
        · -- a call of an operator of `Os`
          obtain ⟨q, hmem, hq⟩ := List.any_eq_true.1 hcall
          simp only [Bool.and_eq_true, beq_iff_eq] at hq
          obtain ⟨⟨⟨hqo, hrd⟩, hlen⟩, harg⟩ := hq
          rcases hI0 : hI with hnil | ⟨Δ₀, hOs, hρ, hLe⟩
          · rw [hnil] at hmem; cases hmem
          obtain ⟨hn1, hn2⟩ := hρ _ hmem
          obtain ⟨q1, ds, rd⟩ := q
          simp only at hqo hrd hlen
          subst hqo hrd
          refine hOs _ hmem K n σ m O R ρ ρ' args hr hn1 hn2 hlen.symm ?_ hnK hKN hs v ev
          intro p hp
          have hp' := List.all_eq_true.1 harg ⟨p, hp⟩ (List.mem_attach _ _)
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq] at hp'
          rcases hp' with ⟨⟨h0, hco⟩, hlo⟩ | ⟨⟨hk, hla⟩, hle⟩
          · exact ⟨fun _ => ⟨core?_sound hco, hlo⟩, fun hk => absurd h0 hk⟩
          · refine ⟨fun h0' => absurd h0' hk, fun _ => ⟨?_, ?_, ?_⟩⟩
            · intro g hg
              rw [hg] at hla
              simp only [lazyArg?, List.any_eq_true, beq_iff_eq] at hla
              obtain ⟨q, hq, rfl⟩ := hla
              exact hLe q hq
            · intro ps b hb
              rw [hb] at hla
              simp [lazyArg?] at hla
            · intro n' σ' m' hn' hs' v' ev'
              have hsz : sizeOf p.1 < sizeOf args := List.sizeOf_lt_of_mem (List.of_mem_zip hp).1
              exact lazyE_rep h hι p.1 (p.2 - 1) n' K N hs' hr hD hI (by omega) hKN hle ev'
        rcases args with _ | ⟨f, _ | ⟨a, _ | ⟨c, rest⟩⟩⟩ <;> try simp at hl
        · rcases hl with hl | ⟨rfl, hnf⟩
          rotate_left
          · -- `~ f` of an expression read at depth `0`
            obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
            refine LRep.canon h (.ground ?_)
            have ⟨l1, l2⟩ := hr.lookup_core (show "~" ∈ coreOps by decide)
            have hl : (tie Oracle.exec w j).lookup ρ "~" = none := by rw [lookup_eq, hw, l1]
            simp only [Ctx.eval] at e5
            rw [den_coreOp (show "~" ∈ coreOps by decide) l2]
            simp only [List.map_cons, List.map_nil]
            have hop : (tie Oracle.exec w j).op σ ρ "~" [f] = Ctx.op.strictOp (tie Oracle.exec w j) σ ρ "~" [f] := by
              unfold Ctx.op; rw [hl]; rfl
            rw [hop] at e5
            have rf : ∀ vf, (tie Oracle.exec w j).ev σ ρ f = .ok vf → Rep M ι vf (M.den ρ' f m) := fun vf ef =>
              (lazyE_rep h hι f 0 j K N hs hr hD hI (by omega) hKN hnf ef).rep
            obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) e5 fun b hb vb eb => by
              simp only [List.mem_singleton] at hb; subst hb
              exact force_ground _ (rf vb eb).1
            obtain ⟨vf, ef, rfl⟩ := mapM_one e2
            have rf' := rf vf ef
            have := strict_rep h hι rfl (show "~" ∈ coreOps by decide) (by simpa using ⟨rf'.1, rf'.2.1⟩) e3
            simp only [List.map] at this ⊢; rw [rf'.2.2]; exact this
          -- `DOMAIN f` of a function at depth `1` or `2`
          obtain ⟨⟨rfl, hd0⟩, hf⟩ := hl
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          refine LRep.canon h (LRep.of_setRep ?_)
          have ⟨l1, l2⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
          have hl : (tie Oracle.exec w j).lookup ρ "DOMAIN" = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          have hop : (tie Oracle.exec w j).op σ ρ "DOMAIN" [f] = Ctx.op.strictOp (tie Oracle.exec w j) σ ρ "DOMAIN" [f] := by
            unfold Ctx.op; rw [hl]; rfl
          rw [hop] at e5
          have rf : ∀ vf, (tie Oracle.exec w j).ev σ ρ f = .ok vf → ∃ k, LRep M ι w K k vf (M.den ρ' f m) := fun vf ef => by
            rcases hf with hf | hf
            · exact ⟨1, lazyE_rep h hι f 1 j K N hs hr hD hI (by omega) hKN hf ef⟩
            · exact ⟨2, lazyE_rep h hι f 2 j K N hs hr hD hI (by omega) hKN hf ef⟩
          obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) e5 fun b hb vb eb => by
            simp only [List.mem_singleton] at hb; subst hb
            obtain ⟨k, rk⟩ := rf vb eb
            exact rk.force _
          obtain ⟨vf, ef, rfl⟩ := mapM_one e2
          have e4 : (tie Oracle.exec w j).strict1 "DOMAIN" vf = .ok v₀ := by rw [← e3]; unfold Ctx.strict; rfl
          obtain ⟨k, rk⟩ := rf vf ef
          have hdm : M.den ρ' (.op "DOMAIN" [f]) m = M.DOMAIN (M.den ρ' f m) := by
            rw [den_coreOp (show "DOMAIN" ∈ coreOps by decide) l2]; rfl
          rw [hdm]
          exact LRep.domain h rk e4
        by_cases hin : o = "\\in" ∨ o = "\\notin"
        · -- `f \in a` and `f \notin a` of a set kept unevaluated, or written out
          have hl' : core? θ O R f = true ∧ lazyE? θ O R Ls Os 1 a = true := by
            rcases hin with rfl | rfl <;> simpa using hl
          obtain ⟨ha, hb⟩ := hl'
          have hoc : o ∈ coreOps := by rcases hin with rfl | rfl <;> simp [coreOps]
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          refine LRep.canon h (.ground ?_)
          have ⟨l1, l2⟩ := hr.lookup_core hoc
          have hl2 : (tie Oracle.exec w j).lookup ρ o = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          rw [den_coreOp hoc l2]
          simp only [List.map_cons, List.map_nil]
          rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [f, a]) hl2 hoc with
            e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
          rotate_left
          · rcases hin with rfl | rfl <;> exact absurd h' (by decide)
          · rcases hin with rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)
          · rcases hin with rfl | rfl <;> rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
          rw [e1] at e5
          have rS : ∀ vS, (tie Oracle.exec w j).ev σ ρ a = .ok vS → LRep M ι w K 1 vS (M.den ρ' a m) := fun vS eS =>
            lazyE_rep h hι a 1 j K N hs hr hD hI (by omega) hKN hb eS
          obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases hin with rfl | rfl <;> decide) e5 fun b hb' vb eb => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
            rcases hb' with rfl | rfl
            · exact force_ground _ (ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ha) eb).1
            · exact (rS vb eb).force _
          obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
          obtain ⟨ga, wa, ea'⟩ := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ha) ea
          have mS := (rS vS eS).memRep h hι
          rcases hin with rfl | rfl
          · rw [strict_in] at e3
            obtain ⟨b, eb, rfl⟩ := bool_map_ok e3
            refine rep_of_holds (isBool_mem h) ?_
            show M.holds (M.mem _ _) ↔ _
            rw [ea']; exact (mS j (by omega) va b ga wa eb).symm
          · rw [strict_notin] at e3
            rcases eb : (tie Oracle.exec w j).mem va vS with _ | b
            · rw [eb] at e3; cases e3
            rw [eb] at e3; cases e3
            refine rep_of_holds isBool_not ?_
            show M.holds (M.not (M.mem _ _)) ↔ _
            rw [holds_not, ea', ← mS j (by omega) va b ga wa eb]; cases b <;> simp
        by_cases ho : o = "app"
        · subst ho
          simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hl
          by_cases ht : tupleAt? θ O R Ls d f a = true
          · exact lazyE_tuple_rep hw hv hE h hι hd5 hs hr hD hnK hKN ht ev
          by_cases hc : recordAt? θ O R Ls d f a = true
          · exact lazyE_record_rep hw hv hE h hι hd5 hs hr hD hnK hKN hc ev
          by_cases hkd : keyedAt? θ O R Ls d f a = true
          · exact lazyE_keyed_rep hw hv hE h hι hd5 hs hr hD hnK hKN hkd ev
          by_cases hfa : fcnAt? θ O R d f a = true
          · exact lazyE_fcnat_rep hw hv hE h hι hs hr hnK hKN hfa ev
          obtain ⟨hf, ha⟩ := (((hl.resolve_right hkd).resolve_right hfa).resolve_right hc).resolve_right ht
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          refine LRep.canon h ?_
          have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
          have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
          rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [f, a]) hl (by decide) with
            e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
          rotate_left
          · exact absurd h' (by decide)
          · rcases h' with h' | h' <;> exact absurd h' (by decide)
          · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
          rw [e1] at e5
          obtain ⟨vs, e2, e3⟩ := strictOp_app e5
          obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
          have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
          have ra := (lazyE_rep h hι a 0 j K N hs hr hD hI (by omega) hKN ha ea).rep
          have rf := lazyE_rep h hι f (d + 1) j K N hs hr hD hI (by omega) hKN hf ef
          simp only [List.map_cons, List.map_nil]
          exact LRep.app h hι rf (by omega) ra e4
        by_cases hco : o = "/\\" ∨ o = "\\/" ∨ o = "=>"
        · rw [if_neg ho, if_pos (by rcases hco with rfl | rfl | rfl <;> simp)] at hl
          obtain ⟨ha, hb⟩ := hl
          have hoc : o ∈ coreOps := by rcases hco with rfl | rfl | rfl <;> simp [coreOps]
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          refine LRep.canon h (.ground ?_)
          have ⟨l1, l2⟩ := hr.lookup_core hoc
          have hl : (tie Oracle.exec w j).lookup ρ o = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          rw [den_coreOp hoc l2]
          simp only [List.map_cons, List.map_nil]
          have e1 : (tie Oracle.exec w j).op σ ρ o [f, a] =
              .bool <$> connective o ((tie Oracle.exec w j).ev σ ρ f >>= asBool) ((tie Oracle.exec w j).ev σ ρ a >>= asBool) := by
            unfold Ctx.op; rw [hl]; rcases hco with rfl | rfl | rfl <;> rfl
          rw [e1] at e5
          obtain ⟨r, ec, rfl⟩ := bool_map_ok e5
          have side : ∀ d, sizeOf d < sizeOf f + sizeOf a + 3 → lazyE? θ O R Ls Os 0 d = true → ∀ b', ((tie Oracle.exec w j).ev σ ρ d >>= asBool) = .ok b' →
              M.den ρ' d m = if b' then M.TRUE else M.FALSE := fun d hsz hd b' eb => by
            rcases ed : (tie Oracle.exec w j).ev σ ρ d with _ | vd
            · rw [ed] at eb; cases eb
            rw [ed] at eb; simp only [bind, Except.bind] at eb
            cases asBool_ok eb
            rw [((lazyE_rep h hι d 0 j K N hs hr hD hI (by omega) hKN hd ed).rep).2.2, ofVal_bool]
          exact rep_ofBool (connective_rep (by simpa using hco) (side f (by omega) ha) (side a (by omega) hb) ec)
        · rw [if_neg ho, if_neg (by simpa [or_assoc] using hco), if_neg (by simpa using hin)] at hl
          obtain ⟨ho2, hab⟩ := hl
          have hoc : o ∈ coreOps := by rcases ho2 with rfl | rfl <;> simp [coreOps]
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          refine LRep.canon h ?_
          have ⟨l1, l2⟩ := hr.lookup_core hoc
          have hl : (tie Oracle.exec w j).lookup ρ o = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          rw [den_coreOp hoc l2]
          simp only [List.map_cons, List.map_nil]
          rw [op_eq _ hl ho2] at e5
          refine .ground ?_
          split at e5
          · rename_i hs'
            cases Expr.eq_of_same f hs'
            cases e5
            rcases ho2 with rfl | rfl
            · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
            · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
          rename_i hns
          replace e5 := predicate_ok e5
          rcases hab with (((⟨hs', -⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩) | hse
          · exact absurd hs' hns
          rotate_left
          · -- two functions read at depth `1` or `2`, kept unevaluated or not
            rcases bothOpen_eq (operand o ((tie Oracle.exec w j).ev σ ρ f)) (operand o ((tie Oracle.exec w j).ev σ ρ a))
              (fun x y => do (tie Oracle.exec w j).strict o (← [x, y].mapM (tie Oracle.exec w j).force)) with e2 | ⟨why, e2⟩
            · rw [e2] at e5
              rcases ea : operand o ((tie Oracle.exec w j).ev σ ρ f) with _ | va
              · rw [ea] at e5; cases e5
              rcases eb : operand o ((tie Oracle.exec w j).ev σ ρ a) with _ | vb
              · rw [ea, eb] at e5; cases e5
              rw [ea, eb] at e5; simp only [bind, Except.bind] at e5
              have ea' := operand_ok_iff.1 ea
              have eb' := operand_ok_iff.1 eb
              obtain ⟨_, ra⟩ : ∃ d, LRep M ι w K d va (M.den ρ' f m) := by
                rcases ha with ha | ha
                · exact ⟨1, lazyE_rep h hι f 1 j K N hs hr hD hI (by omega) hKN ha ea'⟩
                · exact ⟨2, lazyE_rep h hι f 2 j K N hs hr hD hI (by omega) hKN ha ea'⟩
              obtain ⟨_, rb⟩ : ∃ d, LRep M ι w K d vb (M.den ρ' a m) := by
                rcases hb with hb | hb
                · exact ⟨1, lazyE_rep h hι a 1 j K N hs hr hD hI (by omega) hKN hb eb'⟩
                · exact ⟨2, lazyE_rep h hι a 2 j K N hs hr hD hI (by omega) hKN hb eb'⟩
              simp only [List.mapM_cons, List.mapM_nil, ra.force _, rb.force _, bind, Except.bind, pure, Except.pure] at e5
              exact eqop_rep h ho2 (fun e => LRep.eq_any h hι ra rb e) e5
            · rw [e2] at e5; cases e5
          · -- two records or tuples
            rcases bothOpen_eq (operand o ((tie Oracle.exec w j).ev σ ρ f)) (operand o ((tie Oracle.exec w j).ev σ ρ a))
              (fun x y => do (tie Oracle.exec w j).strict o (← [x, y].mapM (tie Oracle.exec w j).force)) with e2 | ⟨why, e2⟩
            · rw [e2] at e5
              rcases ea : operand o ((tie Oracle.exec w j).ev σ ρ f) with _ | va
              · rw [ea] at e5; cases e5
              rcases eb : operand o ((tie Oracle.exec w j).ev σ ρ a) with _ | vb
              · rw [ea, eb] at e5; cases e5
              rw [ea, eb] at e5; simp only [bind, Except.bind] at e5
              have ea' := operand_ok_iff.1 ea
              have eb' := operand_ok_iff.1 eb
              obtain ⟨ka, rka⟩ : ∃ k, KRep M ι w K k va (M.den ρ' f m) := by
                rcases ha with ha | ha
                · exact ⟨1, kOp_krep hw hv hE h hι (by decide) hs hr hD (by omega) hKN ha ea'⟩
                · exact ⟨2, kOp_krep hw hv hE h hι (by decide) hs hr hD (by omega) hKN ha ea'⟩
              obtain ⟨kb, rkb⟩ : ∃ k, KRep M ι w K k vb (M.den ρ' a m) := by
                rcases hb with hb | hb
                · exact ⟨1, kOp_krep hw hv hE h hι (by decide) hs hr hD (by omega) hKN hb eb'⟩
                · exact ⟨2, kOp_krep hw hv hE h hι (by decide) hs hr hD (by omega) hKN hb eb'⟩
              simp only [List.mapM_cons, List.mapM_nil, rka.force _, rkb.force _, bind, Except.bind, pure, Except.pure] at e5
              exact eqop_rep h ho2 (fun e => KRep.eq h hι rka rkb e) e5
            · rw [e2] at e5; cases e5
          · -- a set with an element against `{}`: ref finds them apart, and every model does
            rcases bothOpen_eq (operand o ((tie Oracle.exec w j).ev σ ρ f)) (operand o ((tie Oracle.exec w j).ev σ ρ a))
              (fun x y => do (tie Oracle.exec w j).strict o (← [x, y].mapM (tie Oracle.exec w j).force)) with e2 | ⟨why, e2⟩
            · rw [e2] at e5
              rcases ea : operand o ((tie Oracle.exec w j).ev σ ρ f) with _ | va
              · rw [ea] at e5; cases e5
              rcases eb : operand o ((tie Oracle.exec w j).ev σ ρ a) with _ | vb
              · rw [ea, eb] at e5; cases e5
              rw [ea, eb] at e5; simp only [bind, Except.bind] at e5
              have hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none := fun o ho => by
                rw [hw]; exact (hr.lookup_core ho).1
              have l3 := (hr.lookup_core (show "{}" ∈ coreOps by decide)).2
              have key : 2 ≤ j ∧ ((∃ x l, va = .set (x :: l) ∧ vb = .set []) ∨ ∃ x l, va = .set [] ∧ vb = .set (x :: l)) ∧
                  ¬ M.holds (M.eq (M.den ρ' f m) (M.den ρ' a m)) := by
                rcases hse with ⟨hf, he⟩ | ⟨he, hf⟩
                · obtain rfl := emptyE_eq he
                  obtain ⟨h2, hx, u, hu⟩ := hasE_rep h hw hf hr (operand_ok_iff.1 ea)
                  obtain rfl := ev_empty hc (operand_ok_iff.1 eb)
                  refine ⟨h2, .inl ?_, fun hq => ?_⟩
                  · match va, hx with | .set (x :: l), _ => exact ⟨x, l, rfl, rfl⟩
                  · rw [den_coreOp (show "{}" ∈ coreOps by decide) l3] at hq
                    rw [holds_eq.1 hq] at hu
                    exact absurd ((holds_mem_enum h).1 hu) (by simp)
                · obtain rfl := emptyE_eq he
                  obtain ⟨h2, hx, u, hu⟩ := hasE_rep h hw hf hr (operand_ok_iff.1 eb)
                  obtain rfl := ev_empty hc (operand_ok_iff.1 ea)
                  refine ⟨h2, .inr ?_, fun hq => ?_⟩
                  · match vb, hx with | .set (x :: l), _ => exact ⟨x, l, rfl, rfl⟩
                  · rw [den_coreOp (show "{}" ∈ coreOps by decide) l3] at hq
                    rw [← holds_eq.1 hq] at hu
                    exact absurd ((holds_mem_enum h).1 hu) (by simp)
              obtain ⟨hj2, hv, hne⟩ := key
              have heq : (tie Oracle.exec w j).eq va vb = .ok false := by
                rcases hv with ⟨x, l, rfl, rfl⟩ | ⟨x, l, rfl, rfl⟩
                · exact (eq_set_empty hj2).1
                · exact (eq_set_empty hj2).2
              have hf : ∀ v ∈ [va, vb], (tie Oracle.exec w j).force v = pure v := fun v hv' => by
                rcases hv with ⟨x, l, rfl, rfl⟩ | ⟨x, l, rfl, rfl⟩ <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' <;> rcases hv' with rfl | rfl <;> exact force_set
              rw [mapM_forced _ hf] at e5
              simp only [pure, Except.pure, bind, Except.bind] at e5
              rcases ho2 with rfl | rfl
              · rw [strict_eq, heq] at e5; cases e5
                show Rep M ι (.bool false) (M.eq _ _)
                exact rep_of_holds isBool_eq (by simp only [Bool.false_eq_true, iff_false]; exact hne)
              · rw [strict_ne, heq] at e5; cases e5
                show Rep M ι (.bool true) (M.not (M.eq _ _))
                exact rep_of_holds isBool_not (by rw [holds_not]; exact ⟨fun _ => rfl, fun _ => hne⟩)
            · rw [e2] at e5; cases e5
          rcases bothOpen_eq (operand o ((tie Oracle.exec w j).ev σ ρ f)) (operand o ((tie Oracle.exec w j).ev σ ρ a))
            (fun x y => do (tie Oracle.exec w j).strict o (← [x, y].mapM (tie Oracle.exec w j).force)) with e2 | ⟨why, e2⟩
          · rw [e2] at e5
            rcases ea : operand o ((tie Oracle.exec w j).ev σ ρ f) with _ | va
            · rw [ea] at e5; cases e5
            rcases eb : operand o ((tie Oracle.exec w j).ev σ ρ a) with _ | vb
            · rw [ea, eb] at e5; cases e5
            rw [ea, eb] at e5; simp only [bind, Except.bind] at e5
            have ra := (lazyE_rep h hι f 0 j K N hs hr hD hI (by omega) hKN ha (operand_ok_iff.1 ea)).rep
            have rb := (lazyE_rep h hι a 0 j K N hs hr hD hI (by omega) hKN hb (operand_ok_iff.1 eb)).rep
            rw [mapM_force (tie Oracle.exec w j) (by simp; exact ⟨ra.1, rb.1⟩)] at e5
            have := strict_rep h hι rfl hoc (by simp; exact ⟨⟨ra.1, ra.2.1⟩, rb.1, rb.2.1⟩) e5
            simp only [List.map] at this ⊢; rw [ra.2.2, rb.2.2]; exact this
          · rw [e2] at e5; cases e5
      | letIn x ps b body =>
        intro ev hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_false_iff_not, List.contains_eq_any_beq,
          List.any_eq_true, beq_iff_eq, Bool.not_eq_true] at hl
        obtain ⟨⟨⟨⟨⟨hps, hxr⟩, hxO⟩, hxL⟩, hxOs⟩, hk⟩ := hl
        obtain rfl : ps = [] := List.isEmpty_iff.1 hps
        obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
        refine LRep.canon h ?_
        simp only [Ctx.eval, List.isEmpty_nil, ite_true] at e5
        rw [show M.den ρ' (.letIn x [] b body) = M.den ((x, .exp (M.den ρ' b)) :: ρ') body by rw [den]; simp only [List.isEmpty_nil, ite_true]]
        have hxO' : x ∉ O := fun hx => by simpa using List.any_eq_false.1 hxO x hx
        have hr₂ := EnvRep.hide (x := x) (d := b) (ρ₀ := ρ) (u := M.den ρ' b) (by simpa using hxr) hxO' hr
        have hI₂ : ∀ k, Os = [] ∨ ∃ Δ₀, OpsLRep M ι θ Δ w N Δ₀ Os ∧
            CallInv M Δ ((x, k) :: Ls) Os ((x, .expr b ρ) :: ρ) ((x, .exp (M.den ρ' b)) :: ρ') Δ₀ := fun k => by
          rcases hI with h0 | ⟨Δ₀, hOs, hq, hl⟩
          · exact .inl h0
          refine .inr ⟨Δ₀, hOs, fun q hq' => ?_, fun p hp => ?_⟩
          · have hne : (q.1 == x) = false := by simpa using List.any_eq_false.1 hxOs q hq'
            simpa [List.lookup, hne] using hq q hq'
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨b, ρ, M.den ρ' b, by simp [List.lookup], by simp [List.lookup]⟩
            · have hne : (p.1 == x) = false := by simpa using List.any_eq_false.1 hxL p hp
              obtain ⟨d', ρ₀, e, h1, h2⟩ := hl p hp
              exact ⟨d', ρ₀, e, by simpa [List.lookup, hne] using h1, by simpa [List.lookup, hne] using h2⟩
        have key : ∀ k, k < 500 → lazyB? θ O R k b = true → lazyE? θ O (x :: R) ((x, k) :: Ls) Os d body = true →
            LRep M ι w K d v₀ (M.den ((x, .exp (M.den ρ' b)) :: ρ') body m) := fun k hk5 hb hbody => by
          refine lazyE_rep h hι body d j K N hs hr₂ (fun p hp n' σ' m' hn' hs' v' ev' => ?_) (hI₂ k) (by omega) hKN hbody e5
          rcases List.mem_cons.1 hp with rfl | hp
          · cases n' with
            | zero => exact absurd ev' ev_zero
            | succ i =>
              rw [ev_succ] at ev'
              simp only [Ctx.eval, lookup_eq, List.lookup, beq_self_eq_true, Option.some_or] at ev'
              obtain ⟨v₁, e₁, e₂⟩ := bind_ok ev'
              cases e₂
              rw [show M.den ((x, .exp (M.den ρ' b)) :: ρ') (.name x) m' = M.den ρ' b m' by simp [den, List.lookup]]
              exact ⟨fun _ => (lazyB_rep hw hv hE h hι k i K N hs' hr (by omega) hKN hb e₁).canon h,
                fun hh => absurd hh (by simp only; omega)⟩
          · have hb : (p.1 == x) = false := by simpa using List.any_eq_false.1 hxL p hp
            cases n' with
            | zero => exact absurd ev' ev_zero
            | succ i =>
              rw [ev_succ] at ev'
              simp only [Ctx.eval, lookup_eq, List.lookup, hb, Option.none_or] at ev'
              have := hD p hp (i + 1) σ' m' hn' hs' v' (by rw [ev_succ]; simpa only [Ctx.eval, lookup_eq] using ev')
              simpa only [den, List.lookup, hb] using this
        rcases hk with ⟨hb, hbody⟩ | ⟨hb, hbody⟩
        · exact key 1 (by decide) hb hbody
        · exact key 2 (by decide) hb hbody
      | _ => intro ev hl; simp at hl
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try rw [‹e = _›]
  all_goals try simp only [Expr.op.sizeOf_spec, Expr.except.sizeOf_spec, Expr.letIn.sizeOf_spec, List.cons.sizeOf_spec,
    List.nil.sizeOf_spec]
  all_goals try (have h2 := congrArg sizeOf ‹Expr.op _ _ = Expr.op _ _›
                 simp only [Expr.op.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h2)
  all_goals omega

omit hw hv hE in
/-- A value written out, of depth `d`, is what `Rep` has it. -/
theorem LRep.of_ground {K d : _root_.Nat} {v : Val} {u : U} (r : LRep M ι w K d v u) (g : Ground v) : Rep M ι v u := by
  cases r with
  | ground r => exact r
  | lazySet => cases g
  | lazyFcn => cases g

/-- The soundness of `lazyE?`: where it accepts an expression and ref's value of it is written out, the expression
means that value in every model. -/
theorem lazyE_sound (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {e : Expr}
    {d n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R [] ρ')
    (hD : ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      DRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    {v : Val} (hn : n ≤ N) (hl : lazyE? θ O R Ls [] d e = true) (ev : (tie Oracle.exec w n).ev σ [] e = .ok v)
    (g : Ground v) : M.den ρ' e m = M.ofVal ι v :=
  ((lazyE_rep hw hv hE h hι e d n n N hs hr (fun p hp n' σ m => hD p hp n' n σ m) (.inl rfl) (Nat.le_refl _) hn hl ev).of_ground g).2.2

end Walk

/-- Each operator `opsL?` accepts is one of the module. -/
theorem opsL?_defs {θ : Kinds} {O R : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {Ls : List (_root_.String × _root_.Nat)} :
    ∀ {Os : List OpL}, opsL? θ O R defs Ls Os = true → ∀ q ∈ Os, q.1 ∈ defs.map (·.1)
  | [], _, q, hq => by cases hq
  | q₀ :: rest, h, q, hq => by
    simp only [opsL?, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [opL?] at h
      rcases hl : defs.lookup q.1 with _ | e
      · rw [hl] at h; cases h.1.1
      · exact List.mem_map.2 ⟨(q.1, e), mem_of_lookup hl, rfl⟩
    · exact opsL?_defs h.2 q hq

/-- The operators `opsL?` accepts are `OpsLRep`: each reads its body in the module's scope, by induction on the operators it
may call. -/
theorem opsLRep_of_check {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    {Ls : List (_root_.String × _root_.Nat)} (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs)
    (hΓw : ∀ p ∈ Γ, M.Wf ι p.2) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hE : EnabledOk M ι θ w.defs w) {N : _root_.Nat}
    (hLd : ∀ p ∈ Ls, p.1 ∈ defs.map (·.1)) (hD : DefsLRep M ι Γ defs w Ls)
    (hLe : ∀ p ∈ Ls, ∃ d' ρ₀ e, (([] : Env).lookup p.1 <|> w.defs.lookup p.1) = some (.expr d' ρ₀) ∧
      (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs).lookup p.1 = some (.exp e)) :
    ∀ Os : List OpL, opsL? θ (opsOf defs S) Rs defs Ls Os = true →
      OpsLRep M ι θ w.defs w N (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) Os := by
  intro Os
  induction Os with
  | nil => exact fun _ q hq => by cases hq
  | cons q rest ih =>
    intro hL
    have hLs := hL
    simp only [opsL?, Bool.and_eq_true, Bool.not_eq_true'] at hL
    obtain ⟨⟨hq, hrec⟩, hrest⟩ := hL
    have ih' := ih hrest
    intro q' hq'
    refine (List.mem_cons.1 hq').elim (fun e => ?_) (fun hq'' => ih' q' hq'')
    subst e
    intro K n σ m O R ρ ρ' args hr h1 h2 hlen hargs hnK hKN hs v ev
    obtain ⟨q1, ds, rd⟩ := q'
    simp only at h1 h2 hlen hargs ev ⊢
    simp only [opL?] at hq
    rcases hlk : defs.lookup q1 with _ | ⟨ps, body⟩
    · rw [hlk] at hq; cases hq
    rw [hlk] at hq
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.isEmpty_eq_false_iff, ne_eq] at hq
    obtain ⟨⟨⟨⟨hps, hpl⟩, hnd⟩, hds⟩, hbody⟩ := hq
    have hmem : (q1, ps, body) ∈ defs := mem_of_lookup hlk
    obtain ⟨hlkΔ, G, hlkΔ₀, hG⟩ := mo.lookup_op (M := M) hmem hps hrec (M.constScope ι Γ ++ M.preludeScope)
    have hlkw : w.defs.lookup q1 = some (.op ps body []) := by rw [hwd, hlkΔ]
    have hΔ := (mo.defsRep (M := M) (ι := ι) hΓw (N := N + θ.shift w)).congr fun x => (hwd x).symm
    have hb := EnvRep.nil (w := w) hΔ
    have hops : ∀ x ∈ opsOf defs S, x ∈ defs.map (·.1) := fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact List.mem_map_of_mem (List.mem_filter.1 hq).1
    have hpar : ∀ p ∈ ps, p ∉ reserved ∧ p ∉ opsOf defs S ∧ p ∉ Rs := fun p hp =>
      ⟨((mo.hr _ hmem).2 p hp).1, fun ho => mo.hpa _ hmem p hp (hops p ho), ((mo.hr _ hmem).2 p hp).2⟩
    have hnp : ∀ x ∈ defs.map (·.1), x ∉ ps := fun x hx hxp => mo.hpa _ hmem x hxp hx
    obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
    refine LRep.canon h ?_
    obtain ⟨hrb, hlkb, hlzb⟩ := callEnv (K := K) (n := j) (w := w) (M := M) (ι := ι) (θ := θ) rfl hb hr ps ds args hnd
      (by simpa using hpl) hlen hpar hargs
    simp only [Ctx.eval] at e5
    have hlkc : (tie Oracle.exec w j).lookup ρ q1 = some (.op ps body []) := by
      rw [lookup_eq, h1]; simpa using hlkw
    unfold Ctx.op at e5
    rw [hlkc] at e5
    simp only [show (ps.length != args.length) = false by simp [hpl, hlen], Bool.false_eq_true, ↓reduceIte] at e5
    have hden : M.den ρ' (.op q1 args) = M.den (M.bindParams ps (M.denArgs ρ' args) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) body := by
      rw [den, h2, hlkΔ₀]; exact hG _
    rw [hden]
    refine lazyE_rep (w := w) rfl (by rw [hwv]; exact mo.hv) hE h hι body rd j K N hs hrb ?_ ?_ (by omega) hKN hbody e5
    · intro p hp n' σ' m' hn' hs' v' ev'
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨a, hl1, hl2, hA⟩ := hlzb p hp
        cases n' with
        | zero => exact absurd ev' ev_zero
        | succ i =>
          rw [ev_succ] at ev'
          simp only [Ctx.eval, lookup_eq, hl1, Option.some_or] at ev'
          obtain ⟨v₁, e₁, e₂⟩ := bind_ok ev'
          cases e₂
          rw [den_name_exp hl2]
          have := (hA.2 (Nat.succ_ne_zero _)).2.2 i σ' m' (by omega) hs' v₁ e₁
          rw [Nat.add_sub_cancel] at this
          exact ⟨fun _ => this.canon h, fun hh => absurd hh (by have := lazyPs_lt (fun k hk => by simpa using List.all_eq_true.1 hds k hk) hp; omega)⟩
      · obtain ⟨hn1, hn2⟩ := hlkb p.1 (hnp _ (hLd p hp))
        rw [ev_name_congr (ρ₂ := []) (by rw [hn1]; rfl)] at ev'
        rw [den_name_eq (ρ' := M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) hn2]
        exact hD p hp n' K σ' m' hn' hs' v' ev'
    · by_cases hr0 : rest = []
      · exact .inl hr0
      refine .inr ⟨_, ih', fun q'' hq'' => hlkb q''.1 (hnp _ (opsL?_defs hrest q'' hq'')), fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨a, hl1, hl2, -⟩ := hlzb p hp
        exact ⟨a, ρ, _, by rw [hl1]; rfl, hl2⟩
      · obtain ⟨hn1, hn2⟩ := hlkb p.1 (hnp _ (hLd p hp))
        obtain ⟨d', ρ₀, e, h1', h2'⟩ := hLe p hp
        exact ⟨d', ρ₀, e, by rw [hn1]; simpa using h1', by rw [hn2]; exact h2'⟩

/-! ## The headline: an assumption `lazyE?` reads -/

/-- The definitions `x == [i \in S |-> e]` (of `fcnE?`) and the recursive functions over `Nat` (`natRecL?`), the walk
reads, at depth `1`. -/
def lazyDefsB (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × _root_.Nat) :=
  (defs.filter fun q => q.2.1.isEmpty && (fcnE? θ O R (.name q.1) || natRecL? θ O R q.1 q.2.2)).map fun q => (q.1, 1)

/-- The definitions `x == [a1 |-> e1, ..., an |-> en]` and `x == <<e1, ..., en>>` of elements the walk reads (`lazyDefsB`, `lazyBL?`)
at depth `k`, which `1000 + k` stands for. -/
def lazyDefsK (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × _root_.Nat) :=
  (defs.filter (·.2.1.isEmpty)).flatMap fun q =>
    ([1, 2].filter fun k => keyShape? θ O R (lazyDefsB θ O R defs) k q.2.2).map fun k => (q.1, 1000 + k)

/-- The definitions the walk reads: `x == [i \in Nat |-> e]` and the recursive functions over `Nat` at depth `1`, records and
tuples of such at `1000 + 1`, `1000 + 2`. -/
def lazyDefs (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × _root_.Nat) :=
  lazyDefsB θ O R defs ++ lazyDefsK θ O R defs

theorem defsL?_lazyDefsB (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    defsL? θ O R defs (lazyDefsB θ O R defs) = true := by
  simp only [defsL?, lazyDefsB, List.all_eq_true, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  rintro p ⟨q, ⟨hq, hp1, hp2⟩, rfl⟩
  refine ⟨by show (1 : _root_.Nat) < 500; omega, .inr ⟨by omega, ?_⟩⟩
  rcases hp2 with hp2 | hp2
  · exact .inl hp2
  · exact .inr (List.any_eq_true.2 ⟨q, hq, by simp [hp1, hp2]⟩)

/-- The definitions `lazyDefs` has are the module's, each an expression there, in ref's scope and the module's. -/
theorem lazyDefs_facts {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs O R : List _root_.String}
    (mo : ModOk θ Γ defs vars S Rs) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (ι : _root_.String → U)
    (h : M.Axioms := by assumption) :
    (∀ p ∈ lazyDefs θ O R defs, p.1 ∈ defs.map (·.1)) ∧
    ∀ p ∈ lazyDefs θ O R defs, ∃ d' ρ₀ e, (([] : Env).lookup p.1 <|> w.defs.lookup p.1) = some (.expr d' ρ₀) ∧
      (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs).lookup p.1 = some (.exp e) := by
  have key : ∀ p ∈ lazyDefs θ O R defs, ∃ d, (p.1, [], d) ∈ defs := by
    intro p hp
    simp only [lazyDefs, lazyDefsB, lazyDefsK, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      Bool.and_eq_true] at hp
    rcases hp with ⟨⟨y, ps, d⟩, ⟨hq, hq1, -⟩, rfl⟩ | ⟨⟨y, ps, d⟩, ⟨hq, hq1⟩, k, -, rfl⟩
    · obtain rfl : ps = [] := List.isEmpty_iff.1 hq1
      exact ⟨d, hq⟩
    · obtain rfl : ps = [] := List.isEmpty_iff.1 hq1
      exact ⟨d, hq⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨d, hd⟩ := key p hp
    exact List.mem_map.2 ⟨_, hd, rfl⟩
  · obtain ⟨d, hd⟩ := key p hp
    obtain ⟨h1, Δ₀, h2, -⟩ := mo.lookup_def (M := M) hd (M.constScope ι Γ ++ M.preludeScope)
    exact ⟨d, [], _, by simp [hwd, h1], h2⟩

/-- The records and tuples `lazyDefsK` has are `KRep`s at the depth their elements are read at, in every model: the definition's body is
evaluated in the module's scope, each element being an `LRep` (`lazyBL_rep`), a definition of `Lb` or an expression of the fragment or a
function written out. -/
theorem defsKRep_of_check {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    {Lb Lk : List (_root_.String × _root_.Nat)}
    (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w)
    (hD : DefsLRep M ι Γ defs w Lb)
    (hK : ∀ p ∈ Lk, ∃ k, k < 500 ∧ ∃ q ∈ defs, p = (q.1, 1000 + k) ∧ q.2.1.isEmpty = true ∧
      keyShape? θ (opsOf defs S) Rs Lb k q.2.2 = true) : DefsLRep M ι Γ defs w Lk := by
  intro p hp n K σ m hnK hs v ev
  obtain ⟨k, hk5, ⟨q1, q2, q3⟩, hq, hpq, hq2, hshape⟩ := hK p hp
  obtain rfl : q2 = [] := List.isEmpty_iff.1 hq2
  subst hpq
  have hmem : (q1, [], q3) ∈ defs := hq
  obtain ⟨hl0, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hmem (M.constScope ι Γ ++ M.preludeScope)
  have hD0 := (mo.defsRep hw (N := K + θ.shift w)).congr fun x => (hwd x).symm
  have hr := EnvRep.nil (w := w) hD0
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars := by rw [hwv]; exact mo.hv
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  have hlk : (tie Oracle.exec w j).lookup [] q1 = some (.expr q3 []) := by
    rw [lookup_eq]; simp [hwd q1, hl0]
  have ev' : (tie Oracle.exec w j).ev σ [] q3 = .ok v₀ := by
    simpa [Ctx.eval, hlk] using e5
  refine ⟨fun hlt => absurd hlt (by simp only; omega), fun _ => ?_⟩
  show KRep M ι w K (1000 + k - 1000) v₀.canon (M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) (.name q1) m)
  rw [show 1000 + k - 1000 = k by omega, den, hl', den_agree _ ag]
  obtain ⟨j', v₁, rfl, e6, rfl⟩ := ev_eval ev'
  have hD' : ∀ p ∈ Lb, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      DRep M ι w K p.2 v (M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) (.name p.1) m) :=
    fun p hp n σ m hn hs' v ev => hD p hp n K σ m hn hs' v ev
  cases q3 with
  | record fs =>
    simp only [keyShape?, List.all_eq_true] at hshape
    exact KRep.canon h (KRep.canon h (record_krep h hι (d := k) (K := K) (j := j') (σ := σ) (m := m) (ρ := []) (fs := fs)
      (fun fe hfe vb eb => lazyBL_rep (w := w) rfl hv' hE h hι hk5 hs hr hD' (by omega) (Nat.le_refl K) (hshape fe hfe) eb) e6))
  | op o args =>
    by_cases ho : o = "<<>>"
    · subst ho
      simp only [keyShape?, List.all_eq_true] at hshape
      exact KRep.canon h (KRep.canon h (tuple_krep (w := w) rfl hv' hE h hι hr (d := k) (K := K) (j := j') (σ := σ) (m := m) (bs := args)
        (fun b hb vb eb => lazyBL_rep (w := w) rfl hv' hE h hι hk5 hs hr hD' (by omega) (Nat.le_refl K) (hshape b hb) eb) e6))
    · simp [keyShape?, ho] at hshape
  | _ => simp [keyShape?] at hshape

/-- The definitions `lazyDefs` has are `DRep`s, in every model. -/
theorem defsLRep_lazyDefs {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) :
    DefsLRep M ι Γ defs w (lazyDefs θ (opsOf defs S) Rs defs) := by
  have hB := defsLRep_of_check (Ls := lazyDefsB θ (opsOf defs S) Rs defs) h hι mo hw hwd hwv hE (defsL?_lazyDefsB θ _ Rs _)
  have hKd := defsKRep_of_check (Lb := lazyDefsB θ (opsOf defs S) Rs defs) (Lk := lazyDefsK θ (opsOf defs S) Rs defs)
    h hι mo hw hwd hwv hE hB (fun p hp => by
      simp only [lazyDefsK, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
      obtain ⟨q, ⟨hq, hq1⟩, k, ⟨hk, hshape⟩, rfl⟩ := hp
      refine ⟨k, ?_, q, hq, rfl, hq1, hshape⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega)
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact hB p hp
  · exact hKd p hp

universe u in
/-- Where `ref model` finds an assumption of a module TRUE or FALSE, of such a configuration, and the checkers find
the module of the fragment and the assumption one `lazyE?` reads (functions kept unevaluated, applied, `EXCEPT`ed,
compared, as `model_assume_holds` has only of functions of the fragment), so does every model of TLAPS's axioms
where the constants are as ref has them, at the moment of no variables' values. -/
theorem model_assume_lazy {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    {a : Expr} (ha : lazyE? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (lazyOps θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
        (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
          (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) a) 0 a = true)
    {n : _root_.Nat} {b : Bool} (ev : ((tie Oracle.exec w n).ev .empty [] a >>= asBool) = .ok b) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι [] [])) ↔ b = true) := by
  intro V M hM ι hι
  have hΓw := (modOk?_sound hok).wf hM hι
  obtain ⟨hv, hwd⟩ := mkWorld_defs hsub hw hord
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  have mo := modOk?_sound hok
  have hD := defsLRep_lazyDefs hM hι mo hΓw hwd hv (enabledOk_blind rfl (mkWorld_blind hw).1 (mkWorld_blind hw).2)
  have hr := (mo.envNil (N := n) (w := w) hΓw hwd)
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars := by rw [hv]; exact mo.hv
  have hE : EnabledOk M ι θ w.defs w := enabledOk_blind rfl (mkWorld_blind hw).1 (mkWorld_blind hw).2
  obtain ⟨hLd, hLe⟩ := lazyDefs_facts (M := M) (O := opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) (R := Rs) mo hwd ι
  have hOk := opsL?_lazyOps θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
    (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
    (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) a
  generalize lazyOps θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
    (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
    (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) a = Os at ha hOk
  have hI : Os = [] ∨ ∃ Δ₀, OpsLRep M ι θ w.defs w n Δ₀ Os ∧ CallInv M w.defs
      (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) Os []
      (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) Δ₀ := by
    by_cases h0 : Os = []
    · exact .inl h0
    exact .inr ⟨_, opsLRep_of_check hM hι mo hΓw hwd hv hE hLd hD hLe _ hOk, fun q hq => ⟨rfl, rfl⟩, hLe⟩
  exact holds_of_rep (lazyE_rep (w := w) rfl hv' hE hM hι a 0 n n n (stRep_state (vars := m.vars) fun _ h => by cases h) hr (fun p hp n' σ m => hD p hp n' n σ m) hI
    (Nat.le_refl _) (Nat.le_refl _) ha ev).rep

/-! ## The headline for an invariant `lazyE?` reads -/

/-- Whether an invariant is one `lazyE?` reads, or a name for one, as `invOk?` has it of `atomOk?`. -/
def invL? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat))
    (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Bool :=
  lazyE? θ O R Ls [] 0 e || match e with
  | .name y => match defs.lookup y with
    | some ([], d) => lazyE? θ O R Ls [] 0 d
    | _ => false
  | _ => false

universe u in
/-- Where ref finds an invariant `invL?` accepts TRUE or FALSE at a state, every model does, as `invariant_den` has it
of `InvE`. -/
theorem invariant_den_lazy {M : Model U} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {e : Expr}
    (hinv : invL? θ (opsOf defs S) Rs (lazyDefs θ (opsOf defs S) Rs defs) defs e = true)
    {b : Bool} (ev : Ref.holds md.c s none [] e = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s s)) ↔ b = true := by
  unfold Ref.holds at ev
  rw [hc] at ev
  obtain ⟨va, ea, eb⟩ := bind_ok ev
  cases asBool_ok eb
  have hD := defsLRep_lazyDefs (w := w) hM hι mo hΓw hwd hwv hE
  have hr := (mo.envNil (N := n) (w := w) hΓw hwd)
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars := by rw [hwv]; exact mo.hv
  have key : ∀ d k, k ≤ n → lazyE? θ (opsOf defs S) Rs (lazyDefs θ (opsOf defs S) Rs defs) [] 0 d = true →
      (tie Oracle.exec w k).ev (.mk s none false) [] d = .ok (.bool b) →
      M.sem (M.constScope ι Γ) defs d (M.moment ι s s) = if b then M.TRUE else M.FALSE := fun d k hk hd ev' => by
    have := (lazyE_rep (w := w) rfl hv' hE hM hι d 0 k k n (stRep_state hs) hr (fun p hp n' σ m => hD p hp n' k σ m) (.inl rfl) (Nat.le_refl _) hk hd ev').rep
    unfold Model.sem
    rw [this.2.2, ofVal_bool]
  suffices hh : M.sem (M.constScope ι Γ) defs e (M.moment ι s s) = if b then M.TRUE else M.FALSE by
    rw [hh]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
    · simp only [↓reduceIte, iff_true]; rfl
  unfold invL? at hinv
  simp only [Bool.or_eq_true] at hinv
  rcases hinv with hl | hl
  · exact key e n (Nat.le_refl _) hl ea
  · cases e with
    | name y =>
      simp only at hl
      split at hl
      · rename_i d hq
        have hmem := mem_of_lookup hq
        obtain ⟨hl0, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hmem (M.constScope ι Γ ++ M.preludeScope)
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
        | succ m =>
          rw [tie_ev] at ea
          obtain ⟨v, ev', hv⟩ := map_ok ea
          have hlk : (tie Oracle.exec w m).lookup [] y = some (.expr d []) := by
            rw [lookup_eq]; simp [hwd y, hl0]
          have ev'' : (tie Oracle.exec w m).ev (.mk s none false) [] d = .ok v := by
            simpa [Ctx.eval, hlk] using ev'
          cases canon_bool hv.symm
          unfold Model.sem
          rw [den, hl', den_agree _ ag]
          exact key d m (by omega) hl ev''
      · cases hl
    | _ => cases hl

universe u in
/-- `invariant_holds` of an invariant `invL?` accepts (functions kept unevaluated, applied, `EXCEPT`ed, compared), where
`invariant_den_lazy` stands for `invariant_den`. -/
theorem invariant_holds_lazy {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invL? θ (opsOf defs S) Rs (lazyDefs θ (opsOf defs S) Rs defs) defs e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι Γ) defs e ⟨b k, b k, false⟩) := by
  obtain ⟨init, outside, hin, hall⟩ := Model.check_invariant_holds h hxe hx
  intro V M hM ι hι hΓw b hb0 hbs k
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨s, hrs, hok, hbk⟩ := behavior_reached mo hc hwd hwv hu hi hb hin (fun s hs => (hall s hs).2) hM hι hE hΓw hkM hakM hb0 hbs k
  rw [hbk]
  exact (invariant_den_lazy mo hc hwd hwv hM hι hE hΓw hok hinv (hall s hrs).1).2 rfl

universe u in
/-- Where `ref model` reports an invariant of a module not violated, of
such a configuration and the checkers find the
module and what `ref model` checks of it of the fragment, the invariant
holds at every state of every behavior of the specification, in every
model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_invariant_lazy {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invL? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e ⟨b k, b k, false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => invariant_holds_lazy (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hk hak hi hb h hxe
    hinv hx V M hM ι hι ((modOk?_sound hok).wf hM hι)

universe u in
/-- The value ref gives an expression `lazyE?` reads, on standard input with no module, of a value written out, is
its meaning in every model of TLAPS's axioms, at every moment not primed (`model_value`, of functions kept unevaluated). -/
theorem model_value_lazy {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e : Expr}
    (hl : lazyE? θ [] [] [] [] 0 e = true) {v : Val} (ev : (world .exec {}).ev .empty [] e = .ok v) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → M.Wf ι v ∧ M.sem [] [] e m = M.ofVal ι v := by
  intro V M hM ι hι m hm
  have mo : ModOk θ [] [] [] [] [] := modOk?_sound (by simp [modOk?, spanOk?, hk])
  have hs : StRep M ι .empty m := by
    unfold St.empty StRep
    exact ⟨fun h => absurd (hm.symm.trans h) Bool.false_ne_true, fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩
  have hr := mo.envNil (N := fuel) (M := M) (ι := ι) (w := {}) (fun _ h => by cases h) (fun _ => rfl)
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ ({} : World).vars := fun _ _ h => by cases h
  have r := lazyE_rep (w := {}) rfl hv' (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) hM hι e 0 fuel fuel fuel hs hr
    (fun _ h => by cases h) (.inl rfl) (Nat.le_refl _) (Nat.le_refl _) hl ev
  have r := r.rep
  exact ⟨r.2.1, r.2.2⟩

/-- The states `Model.check` counts are those of the graph of the levels it searched. -/
theorem _root_.Manyanlib.Ref.Model.check_states {md : Ref.Model} {v} (h : md.check = .ok v) :
    ∃ levels init, md.explore = .ok (levels, init) ∧ v.states = (graph levels).states.size := by
  have peel : ∀ {α β} {x : Ref.M α} {f : α → Ref.M β} {r}, x >>= f = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α β x f r h
    cases hx : x with
    | error => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  unfold Ref.Model.check Ref.Model.verdict at h
  obtain ⟨⟨levels, init⟩, hx, h⟩ := peel (soft_ok h)
  obtain ⟨⟨invs, dl⟩, he, h⟩ := peel h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨levels, init, hx, rfl⟩

universe u in
/-- Where `ref model` finds no state, no model of TLAPS's axioms, where the constants are as ref has them, has an
initial state: so there is no state to deadlock, whether the specification has a next-state action or not. -/
theorem no_initial_state {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) (hs : r.states = 0) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, ¬ modelInit M ι Γ defs vars md (b 0) := by
  obtain ⟨levels, outside, hex, hsz⟩ := Manyanlib.Ref.Model.check_states h
  obtain ⟨init, hin, -, hreach⟩ := Manyanlib.Ref.Model.states_exact hex
  intro V M hM ι hι hΓw b hb0
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨hI0, -⟩ := reached mo hc hwd hwv hu hi hb hin hM hι hE hΓw hkM hakM
  obtain ⟨u, hu', -⟩ := hI0 _ hb0
  have h0 : (graph levels).states.size = 0 := hsz ▸ hs
  have := (hreach u).2 ⟨0, .init hu'⟩
  rw [Array.eq_empty_of_size_eq_zero h0] at this
  simp at this

universe u in
/-- Where `ref model` finds no state, of such a configuration, and the checkers find the module, what `ref model`
checks of it, no model of TLAPS's axioms, where the constants are as ref has them, has an initial state: there is no
state to deadlock, whatever its next-state action, or that it has none. -/
theorem model_no_initial_state {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) (hs : r.states = 0) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, ¬ modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => no_initial_state (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hk hak hi hb h hs V M hM ι hι ((modOk?_sound hok).wf hM hι)


universe u in
/-- Where `ref model` reports an invariant violated, of invariants `invL?` accepts, a run of the specification ends at a state
the invariant is false of, in every model where the module's constants and the run's states are as ref has them
(`invariant_violated`, with `invariant_den_lazy` for `invariant_den`). -/
theorem invariant_violated_lazy {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {x d} (h : md.ReportsInvariant x d) (he : ∀ e, (x, e) ∈ md.invariants → invL? θ (opsOf defs S) Rs (lazyDefs θ (opsOf defs S) Rs defs) defs e = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) →
      (specSys M ι Γ defs md).init (p 0) ∧ (∀ i < k, (specSys M ι Γ defs md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι (p k) (p k))) := by
  obtain ⟨e, init, outside, hxe, hin, hw⟩ := Model.reports_invariant h
  have run : ∃ is, md.initStates = .ok is ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), p 0 ∈ is ∧
      (∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss) ∧ Ref.holds md.c (p k) none [] e = .ok false := by
    rcases hw with ⟨k, s, -, hr, hf⟩ | ⟨-, t, is, his, ht, -, hf⟩ | ⟨k, s, ss, t, -, hr, hss, hts, -, -, hf⟩
    · obtain ⟨is, his, p, h0, hs, hk⟩ := reach_run hin hr
      exact ⟨is, his, k, p, h0, hs, hk ▸ hf⟩
    · exact ⟨is, his, 0, fun _ => t, ht, fun _ h => absurd h (Nat.not_lt_zero _), hf⟩
    · obtain ⟨is, his, p, h0, hs, hk⟩ := reach_run hin hr
      refine ⟨is, his, k + 1, fun i => if i ≤ k then p i else t, by simpa using h0, fun i hi => ?_,
        show Ref.holds md.c (if k + 1 ≤ k then p (k + 1) else t) none [] e = .ok false by rw [if_neg (by omega)]; exact hf⟩
      by_cases e' : i + 1 ≤ k
      · simp only [Nat.le_of_succ_le e', e', ↓reduceIte]; exact hs i (by omega)
      · have : i = k := by omega
        subst this
        simp only [Nat.le_refl, ↓reduceIte, e', hk]
        exact ⟨ss, hss, hts⟩
  obtain ⟨is, his, k, p, h0, hs, hf⟩ := run
  refine ⟨e, hxe, k, p, fun V M hM ι hι hΓw => ?_⟩
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨ok, hinit, hstep⟩ := run_sound mo hc hwd hwv hu hi hb his h0 hs V M hM ι hι hΓw
    fun i hik q hq => (run_ok mo hc hwd hwv hu hi hb his h0 hs hM hι hE hΓw i hik q hq).2.2
  refine ⟨hinit, hstep, ?_⟩
  intro hh
  exact absurd ((invariant_den_lazy mo hc hwd hwv hM hι hE hΓw (ok k (Nat.le_refl _)) (he _ hxe) hf).1 hh) Bool.false_ne_true

universe u in
/-- Where `ref model` reports an invariant violated, of a module and an invariant `invL?` accepts (functions kept unevaluated), a run of the specification ends at a state the invariant is false of, in every model of TLAPS's axioms
where the constants are as ref has them: the violated half of `model_invariant_lazy`. -/
theorem model_invariant_violated_lazy {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {x d} (h : md.ReportsInvariant x d) (hinv : ∀ e, (x, e) ∈ md.invariants → invL? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧
      (∀ i < k, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e (M.moment ι (p k) (p k))) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, hxe, k, p, hp⟩ := invariant_violated_lazy (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hi hb h hinv
  exact ⟨e, hxe, k, p, fun V M hM ι hι => hp V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

end Manyanlib.Ref.Spec.Model
