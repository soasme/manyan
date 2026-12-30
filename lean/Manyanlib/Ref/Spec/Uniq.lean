import Manyanlib.Ref.Spec.Rename

/-!
# Each `LET` its own name

`Kinds` (`Decide.lean`) is read by name, so two `LET`s of one name that
need different kinds of their parameters have no one guess. `Expr.uniq`
writes each `LET`'s operator under a name no other has, by where the
`LET` stands: `den_uniq` says that leaves what the expression means as it
is, in any scope. Bound names are left alone and shadowing is kept
(`UOk`, `Rel`): a name is renamed only where a `LET` binds it.
-/
namespace Manyanlib.Ref

/-- The names `Den.lean` reads by what they are, not by what a scope binds
them to: a `LET` of one is never renamed. -/
def specials : List String := ["@", "$self", "$any", "SelectSeq"]

/-- Every name `e` writes: used, bound or a parameter. -/
def Expr.written : Expr → List String
  | .op o args => o :: args.flatMap fun a => a.written
  | .name x => [x]
  | .bind _ x S body => x :: S.written ++ body.written
  | .lambda ps body => ps ++ body.written
  | .record fs | .recordSet fs => fs.flatMap (·.2.written)
  | .except f us => f.written ++ us.flatMap fun u => u.1.flatMap (fun k => k.written) ++ u.2.written
  | .letIn x ps d body => x :: ps ++ d.written ++ body.written
  | .case arms other => arms.flatMap (fun pa => pa.1.written ++ pa.2.written) ++
      (other.attach.map fun ⟨o, _⟩ => o.written).getD []
  | _ => []
termination_by e => sizeOf e
decreasing_by expr_dec

/-- The `i`-th part of what stands at `path`. -/
def subPath (path : String) (i : Nat) : String := path ++ "." ++ toString i

/-- The name of the `LET` of `x` at `path`: longer than any name `e` writes
(`L`), and than the name of any `LET` it stands in. -/
def uniqName (L : Nat) (path x : String) : String := ("".pushn '#' L ++ path) ++ "/" ++ x

/-- Where the body of the `LET` of `x` at `path` stands. -/
def letPath (path x : String) : String := (path ++ "/" ++ x) ++ ".1"

/-- `m` where the names `K` are bound afresh: not renamed. -/
def shadow (K : List String) (m : String → String) : String → String := fun y => if y ∈ K then y else m y

/-- `e` with each `LET`'s operator named `uniqName` of where it stands,
and each use of it, where `m` says what a name is now called (a `LET` the
name is under, or none). -/
def Expr.uniqAt (L : Nat) (m : String → String) (path : String) : Expr → Expr
  | .name x => .name (m x)
  | .op o args => .op (m o) (args.zipIdx.attach.map fun a => a.1.1.uniqAt L m (subPath path a.1.2))
  | .bind b x S body => .bind b x (S.uniqAt L m (subPath path 0)) (body.uniqAt L (shadow [x] m) (subPath path 1))
  | .lambda ps body => .lambda ps (body.uniqAt L (shadow ps m) (subPath path 0))
  | .record fs => .record (fs.zipIdx.attach.map fun a => (a.1.1.1, a.1.1.2.uniqAt L m (subPath path a.1.2)))
  | .recordSet fs => .recordSet (fs.zipIdx.attach.map fun a => (a.1.1.1, a.1.1.2.uniqAt L m (subPath path a.1.2)))
  | .except f us => .except (f.uniqAt L m (subPath path 0))
      (us.zipIdx.attach.map fun u =>
        (u.1.1.1.zipIdx.attach.map fun k => k.1.1.uniqAt L m (subPath (subPath path (u.1.2 + 1)) (k.1.2 + 1)),
          u.1.1.2.uniqAt L m (subPath (subPath path (u.1.2 + 1)) 0)))
  | .letIn x ps d body =>
    let x' := if x ∈ specials then x else uniqName L path x
    .letIn x' ps (d.uniqAt L (shadow ps m) (subPath path 0))
      (body.uniqAt L (fun y => if y = x then x' else m y) (letPath path x))
  | .case arms o => .case (arms.zipIdx.attach.map fun a =>
        (a.1.1.1.uniqAt L m (subPath (subPath path a.1.2) 0), a.1.1.2.uniqAt L m (subPath (subPath path a.1.2) 1)))
      (o.attach.map fun e => e.1.uniqAt L m (subPath path arms.length))
  | e => e
termination_by e => sizeOf e
decreasing_by
  all_goals
    (try have := List.sizeOf_lt_of_mem (List.fst_mem_of_mem_zipIdx a.2))
    (try have := sizeOf_mem_snd (List.fst_mem_of_mem_zipIdx a.2))
    (try have := sizeOf_mem_fst (List.fst_mem_of_mem_zipIdx a.2))
    (try have := sizeOf_mem_snd (List.fst_mem_of_mem_zipIdx u.2))
    (try have := sizeOf_mem_fst (List.fst_mem_of_mem_zipIdx u.2))
    (try have := List.sizeOf_lt_of_mem (List.fst_mem_of_mem_zipIdx k.2))
    (try have := sizeOf_of_some e.2)
  expr_dec

/-- The whole expression `e` with each `LET` its own name. -/
def Expr.uniq (e : Expr) : Expr :=
  e.uniqAt (((specials ++ e.written).map String.length).sum + 1) id ""

theorem uniqAt_op (L : Nat) (m : String → String) (path o : String) (args : List Expr) :
    (Expr.op o args).uniqAt L m path = .op (m o) (args.zipIdx.map fun a => a.1.uniqAt L m (subPath path a.2)) := by
  rw [Expr.uniqAt]; exact congrArg _ (List.attach_map_val (f := fun (a : Expr × Nat) => a.1.uniqAt L m (subPath path a.2)))

theorem uniqAt_record (L : Nat) (m : String → String) (path : String) (fs : List (String × Expr)) :
    (Expr.record fs).uniqAt L m path = .record (fs.zipIdx.map fun a => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))) := by
  rw [Expr.uniqAt]
  exact congrArg _ (List.attach_map_val (f := fun (a : (String × Expr) × Nat) => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))))

theorem uniqAt_recordSet (L : Nat) (m : String → String) (path : String) (fs : List (String × Expr)) :
    (Expr.recordSet fs).uniqAt L m path = .recordSet (fs.zipIdx.map fun a => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))) := by
  rw [Expr.uniqAt]
  exact congrArg _ (List.attach_map_val (f := fun (a : (String × Expr) × Nat) => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))))

theorem uniqAt_except (L : Nat) (m : String → String) (path : String) (f : Expr) (us : List (List Expr × Expr)) :
    (Expr.except f us).uniqAt L m path = .except (f.uniqAt L m (subPath path 0)) (us.zipIdx.map fun u =>
      (u.1.1.zipIdx.map fun k => k.1.uniqAt L m (subPath (subPath path (u.2 + 1)) (k.2 + 1)),
        u.1.2.uniqAt L m (subPath (subPath path (u.2 + 1)) 0))) := by
  rw [Expr.uniqAt]
  congr 1
  rw [← List.attach_map_val (l := us.zipIdx) (f := fun (u : (List Expr × Expr) × Nat) =>
    (u.1.1.zipIdx.map fun k => k.1.uniqAt L m (subPath (subPath path (u.2 + 1)) (k.2 + 1)),
      u.1.2.uniqAt L m (subPath (subPath path (u.2 + 1)) 0)))]
  refine List.map_congr_left fun x _ => ?_
  congr 1
  exact List.attach_map_val (f := fun (k : Expr × Nat) => k.1.uniqAt L m (subPath (subPath path (x.1.2 + 1)) (k.2 + 1)))

theorem uniqAt_case (L : Nat) (m : String → String) (path : String) (arms : List (Expr × Expr)) (o : Option Expr) :
    (Expr.case arms o).uniqAt L m path = .case (arms.zipIdx.map fun a =>
      (a.1.1.uniqAt L m (subPath (subPath path a.2) 0), a.1.2.uniqAt L m (subPath (subPath path a.2) 1)))
      (o.map fun e => e.uniqAt L m (subPath path arms.length)) := by
  rw [Expr.uniqAt]
  congr 1
  · exact List.attach_map_val (f := fun (a : (Expr × Expr) × Nat) => (a.1.1.uniqAt L m (subPath (subPath path a.2) 0), a.1.2.uniqAt L m (subPath (subPath path a.2) 1)))
  · exact Option.attach_map_val (o := o) (f := fun (e : Expr) => e.uniqAt L m (subPath path arms.length))

theorem length_le_sum {x : String} : ∀ {l : List String}, x ∈ l → x.length ≤ (l.map String.length).sum
  | _ :: _, .head _ => by simp
  | _ :: _, .tail _ h => by have := length_le_sum h; simp; omega

/-- The names a `uniqAt` that `L` serves reads: all shorter than `L`. -/
theorem written_short {e : Expr} {x : String} (h : x ∈ specials ++ e.written) :
    x.length < ((specials ++ e.written).map String.length).sum + 1 := by
  have := length_le_sum h; omega

theorem subPath_length (path : String) (i : Nat) : path.length ≤ (subPath path i).length := by
  simp [subPath, String.length_append]; omega

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- What a `uniqAt` of names `N`, with `L` longer than each, has done by a
`path` of length `n`: a name `m` renames, it renames to one `L` long or
more and no longer than `L + n`; the `specials` it leaves. -/
structure UOk (N : List _root_.String) (L : _root_.Nat) (m : _root_.String → _root_.String) (n : _root_.Nat) : Prop where
  fresh : ∀ y ∈ N, m y = y ∨ (L ≤ (m y).length ∧ (m y).length ≤ L + n)
  special : ∀ s ∈ specials, m s = s

theorem UOk.mono {N : List _root_.String} {L : _root_.Nat} {m : _root_.String → _root_.String} {n k : _root_.Nat} (h : UOk N L m n) (hk : n ≤ k) :
    UOk N L m k :=
  ⟨fun y hy => (h.fresh y hy).imp_right fun ⟨a, b⟩ => ⟨a, by omega⟩, h.special⟩

/-- `m` and the scope `ρ` of what is renamed say what `ρ'` of what is not does,
of each name in `N`; a name renamed is one `ρ'` binds. -/
def Rel (N : List _root_.String) (m : _root_.String → _root_.String) (ρ ρ' : Scope U) : Prop :=
  ∀ y ∈ N, ρ.lookup (m y) = ρ'.lookup y ∧ (m y ≠ y → (ρ'.lookup y).isSome)

theorem Rel.id (N : List _root_.String) (ρ : Scope U) : Rel N id ρ ρ := fun _ _ => ⟨rfl, fun h => absurd rfl h⟩

/-- Names bound alike on both sides: none of them renamed, none an image. -/
theorem Rel.push {N : List _root_.String} {L : _root_.Nat} {m m' : _root_.String → _root_.String} {n : _root_.Nat} {ρ ρ' : Scope U}
    (h : Rel N m ρ ρ') (hU : UOk N L m n) (hN : ∀ x ∈ N, x.length < L) (l : Scope U)
    (hK : ∀ k ∈ l.map (·.1), k ∈ N) (hm' : ∀ y ∈ N, m' y = if y ∈ l.map (·.1) then y else m y) :
    Rel N m' (l ++ ρ) (l ++ ρ') := by
  intro y hy
  rw [hm' y hy]
  by_cases hk : y ∈ l.map (·.1)
  · simp only [hk, ite_true]
    rw [lookup_app_mem hk, lookup_app_mem hk]
    exact ⟨rfl, fun h => absurd rfl h⟩
  · simp only [hk, ite_false]
    have hmk : m y ∉ l.map (·.1) := fun hm => by
      rcases hU.fresh y hy with e | ⟨hl, _⟩
      · exact hk (e ▸ hm)
      · have := hN _ (hK _ hm); omega
    rw [lookup_app_not hmk, lookup_app_not hk]
    refine ⟨(h y hy).1, fun hne => ?_⟩
    have := (h y hy).2 hne
    cases hl : ρ'.lookup y <;> simp_all

/-- A `LET` of `x`, renamed `x'`, longer than any image so far. -/
theorem Rel.ren {N : List _root_.String} {L : _root_.Nat} {m m' : _root_.String → _root_.String} {n : _root_.Nat} {ρ ρ' : Scope U}
    (h : Rel N m ρ ρ') (hU : UOk N L m n) (hN : ∀ x ∈ N, x.length < L) {x x' : _root_.String}
    (hlen : L + n < x'.length) (μ : Meaning U)
    (hm' : ∀ y ∈ N, m' y = if y = x then x' else m y) :
    Rel N m' ((x', μ) :: ρ) ((x, μ) :: ρ') := by
  intro y hy
  rw [hm' y hy]
  by_cases hyx : y = x
  · subst hyx
    simp [List.lookup]
  · simp only [hyx, ite_false]
    have hmx : m y ≠ x' := fun he => by
      rcases hU.fresh y hy with e | ⟨hl, hr⟩
      · have := hN y hy; rw [e] at he; subst he; omega
      · rw [he] at hr; omega
    have h1 : ((x', μ) :: ρ).lookup (m y) = ρ.lookup (m y) := by simp [List.lookup, beq_eq_false_iff_ne.2 hmx]
    have h2 : ((x, μ) :: ρ').lookup y = ρ'.lookup y := by simp [List.lookup, beq_eq_false_iff_ne.2 hyx]
    rw [h1, h2]
    exact h y hy

end Manyanlib.Ref.Spec.Model
