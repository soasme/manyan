import Manyanlib.Ref.Spec.Rename

/-!
# Each `LET` its own name

`Kinds` (`Decide.lean`) is read by name, so two `LET`s of one name that
need different kinds of their parameters have no one guess. `Expr.uniq`
writes each `LET`'s operator under a name no other has, by where the
`LET` stands: `den_uniq` says that leaves what the expression means as it
is, in any scope. Bound names are left alone and shadowing is kept
(`UOk`, `URel`): a name is renamed only where a `LET` binds it.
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
def shadow (K : List String) (m : String → String) (y : String) : String := if y ∈ K then y else m y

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

theorem uniqAt_name_of {L : Nat} {m : String → String} {path : String} {e : Expr} {w : String}
    (h : e.uniqAt L m path = .name w) : ∃ z, e = .name z ∧ w = m z := by
  cases e with
  | name z => rw [Expr.uniqAt] at h; cases h; exact ⟨z, rfl, rfl⟩
  | op o args => rw [uniqAt_op] at h; cases h
  | record fs => rw [uniqAt_record] at h; cases h
  | recordSet fs => rw [uniqAt_recordSet] at h; cases h
  | except f us => rw [uniqAt_except] at h; cases h
  | case arms o => rw [uniqAt_case] at h; cases h
  | bool b => simp [Expr.uniqAt] at h
  | int n => simp [Expr.uniqAt] at h
  | str t => simp [Expr.uniqAt] at h
  | bind b x S body => rw [Expr.uniqAt] at h; cases h
  | lambda ps body => rw [Expr.uniqAt] at h; cases h
  | letIn x ps d body => rw [Expr.uniqAt] at h; cases h

theorem uniqAt_shape {L : Nat} {m : String → String} {path : String} {e : Expr}
    (hx : ∀ x, e ≠ .name x) (hl : ∀ ps b, e ≠ .lambda ps b) :
    (∀ x, e.uniqAt L m path ≠ .name x) ∧ ∀ ps b, e.uniqAt L m path ≠ .lambda ps b := by
  cases e with
  | name z => exact absurd rfl (hx z)
  | lambda ps b => exact absurd rfl (hl ps b)
  | op o args => rw [uniqAt_op]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | record fs => rw [uniqAt_record]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | recordSet fs => rw [uniqAt_recordSet]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | except f us => rw [uniqAt_except]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | case arms o => rw [uniqAt_case]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | bool b => simp [Expr.uniqAt]
  | int n => simp [Expr.uniqAt]
  | str t => simp [Expr.uniqAt]
  | bind b x S body => rw [Expr.uniqAt]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | letIn x ps d body => rw [Expr.uniqAt]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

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
def URel (N : List _root_.String) (m : _root_.String → _root_.String) (ρ ρ' : Scope U) : Prop :=
  ∀ y ∈ N, ρ.lookup (m y) = ρ'.lookup y ∧ (m y ≠ y → (ρ'.lookup y).isSome)

theorem URel.id (N : List _root_.String) (ρ : Scope U) : URel N id ρ ρ := fun _ _ => ⟨rfl, fun h => absurd rfl h⟩

/-- Names bound alike on both sides: none of them renamed, none an image. -/
theorem URel.push {N : List _root_.String} {L : _root_.Nat} {m m' : _root_.String → _root_.String} {n : _root_.Nat} {ρ ρ' : Scope U}
    (h : URel N m ρ ρ') (hU : UOk N L m n) (hN : ∀ x ∈ N, x.length < L) (l : Scope U)
    (hK : ∀ k ∈ l.map (·.1), k ∈ N) (hm' : ∀ y ∈ N, m' y = if y ∈ l.map (·.1) then y else m y) :
    URel N m' (l ++ ρ) (l ++ ρ') := by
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
theorem URel.ren {N : List _root_.String} {L : _root_.Nat} {m m' : _root_.String → _root_.String} {n : _root_.Nat} {ρ ρ' : Scope U}
    (h : URel N m ρ ρ') (hU : UOk N L m n) (hN : ∀ x ∈ N, x.length < L) {x x' : _root_.String}
    (hlen : L + n < x'.length) (μ : Meaning U)
    (hm' : ∀ y ∈ N, m' y = if y = x then x' else m y) :
    URel N m' ((x', μ) :: ρ) ((x, μ) :: ρ') := by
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

theorem UOk.shadow {N : List _root_.String} {L : _root_.Nat} {m : _root_.String → _root_.String} {n : _root_.Nat}
    (K : List _root_.String) (h : UOk N L m n) : UOk N L (shadow K m) n := by
  refine ⟨fun y hy => ?_, fun s hs => ?_⟩
  · by_cases hk : y ∈ K
    · left; simp [Ref.shadow, hk]
    · simp only [Ref.shadow, hk, ite_false]; exact h.fresh y hy
  · simp only [Ref.shadow]; split <;> simp [h.special s hs]

theorem map_eq_zipIdx {α β : Type _} (g : α → β) (l : List α) : l.map g = l.zipIdx.map fun p => g p.1 := by
  conv => lhs; rw [← List.zipIdx_map_fst 0 l]
  rw [List.map_map]; rfl

theorem map_zipIdx_eq {α β : Type _} (l : List α) (f : α × _root_.Nat → β) (g : α → β)
    (h : ∀ p ∈ l.zipIdx, f p = g p.1) : l.zipIdx.map f = l.map g := by
  rw [map_eq_zipIdx g l]; exact List.map_congr_left h

/-- `denArgs_map`, where the arguments are read off a list `l`. -/
theorem denArgs_gen {α : Type _} {ρ ρ' : Scope U} (proj g : α → Expr) : ∀ l : List α,
    (∀ a ∈ l, M.den ρ (g a) = M.den ρ' (proj a)) →
    (∀ a ∈ l, ∀ x, proj a = .name x → ∃ x', g a = .name x' ∧ ρ.lookup x' = ρ'.lookup x) →
    (∀ a ∈ l, ∀ ps b, proj a = .lambda ps b → ∃ b', g a = .lambda ps b' ∧
      ∀ es : List (Exp U), M.den (M.bindParams ps (es.map .exp) ++ ρ) b' = M.den (M.bindParams ps (es.map .exp) ++ ρ') b) →
    (∀ a ∈ l, (∀ x, proj a ≠ .name x) → (∀ ps b, proj a ≠ .lambda ps b) → (∀ x, g a ≠ .name x) ∧ ∀ ps b, g a ≠ .lambda ps b) →
    M.denArgs ρ (l.map g) = M.denArgs ρ' (l.map proj)
  | [], _, _, _, _ => by rw [List.map_nil, List.map_nil, denArgs, denArgs]
  | a :: l, hd, hn, hl, ho => by
    have ih := denArgs_gen proj g l (fun a h => hd a (.tail _ h)) (fun a h => hn a (.tail _ h))
      (fun a h => hl a (.tail _ h)) (fun a h => ho a (.tail _ h))
    have e1 := hd a (.head _)
    have hn1 := hn a (.head _)
    have hl1 := hl a (.head _)
    have ho1 := ho a (.head _)
    rw [List.map_cons, List.map_cons]
    generalize proj a = pa at e1 hn1 hl1 ho1 ⊢
    generalize g a = ga at e1 hn1 hl1 ho1 ⊢
    cases pa with
    | name x =>
      obtain ⟨x', rfl, hlk⟩ := hn1 x rfl
      simp only [denArgs, ih, e1, hlk]
    | lambda ps b =>
      obtain ⟨b', rfl, he⟩ := hl1 ps b rfl
      simp only [denArgs, ih, he]
    | _ =>
      obtain ⟨n1, n2⟩ := ho1 (fun _ h => by cases h) (fun _ _ h => by cases h)
      conv => lhs; unfold denArgs
      conv => rhs; unfold denArgs
      split
      · exact absurd rfl (n2 _ _)
      · exact absurd rfl (n1 _)
      · rw [ih, e1]

theorem URel.params {N : List _root_.String} {L : _root_.Nat} {m : _root_.String → _root_.String} {n : _root_.Nat}
    {ρ ρ' : Scope U} (h : URel N m ρ ρ') (hU : UOk N L m n) (hN : ∀ x ∈ N, x.length < L)
    (ps : List _root_.String) (hps : ∀ x ∈ ps, x ∈ N) (as : List (Arg U)) :
    URel N (shadow ps m) (M.bindParams ps as ++ ρ) (M.bindParams ps as ++ ρ') :=
  h.push hU hN _ (by rw [bindParams_keys]; exact hps) (fun y _ => by rw [bindParams_keys]; rfl)

theorem den_uniqAt {N : List _root_.String} {L : _root_.Nat} (hN : ∀ x ∈ N, x.length < L)
    (hS : ∀ s ∈ specials, s ∈ N) :
    ∀ (e : Expr) {m : _root_.String → _root_.String} {path : _root_.String} {ρ ρ' : Scope U},
      (∀ x ∈ e.written, x ∈ N) → UOk N L m path.length → URel N m ρ ρ' →
      M.den ρ (e.uniqAt L m path) = M.den ρ' e
  | .bool _, _, _, _, _, _, _, _ | .int _, _, _, _, _, _, _, _ | .str _, _, _, _, _, _, _, _ => by
    simp [Expr.uniqAt, den]
  | .lambda .., _, _, _, _, _, _, _ => by rw [Expr.uniqAt, den, den]
  | .name x, m, path, ρ, ρ', hE, hU, h => by
    have hx : x ∈ N := hE x (by simp [Expr.written])
    obtain ⟨h1, h2⟩ := h x hx
    rw [Expr.uniqAt, den, den, h1]
    cases hl : ρ'.lookup x with
    | none =>
      have hm : m x = x := by
        refine Classical.byContradiction fun hne => ?_
        have := h2 hne; rw [hl] at this; cases this
      rw [hm]
    | some μ => cases μ <;> rfl
  | .op o args, m, path, ρ, ρ', hE, hU, h => by
    have ho : o ∈ N := hE o (by simp [Expr.written])
    have hA : ∀ a ∈ args, ∀ x ∈ a.written, x ∈ N := fun a ha x hx =>
      hE x (by simp only [Expr.written, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨a, ha, hx⟩)
    have IH : ∀ p ∈ args.zipIdx, M.den ρ (p.1.uniqAt L m (subPath path p.2)) = M.den ρ' p.1 := fun p hp =>
      have hmem := List.fst_mem_of_mem_zipIdx hp
      have := List.sizeOf_lt_of_mem hmem
      den_uniqAt hN hS p.1 (hA _ hmem) (hU.mono (subPath_length _ _)) h
    obtain ⟨h1, h2⟩ := h o ho
    rw [uniqAt_op, den, den, h1]
    cases hl : ρ'.lookup o with
    | none =>
      have hmo : m o = o := by
        refine Classical.byContradiction fun hne => ?_
        have := h2 hne; rw [hl] at this; cases this
      dsimp only
      rw [hmo, denList_eq, denList_eq, List.map_map]
      exact congrArg (M.prim o) (map_zipIdx_eq args _ _ (fun p hp => IH p hp))
    | some μ =>
      cases μ with
      | exp e =>
        have : (args.zipIdx.map fun a => a.1.uniqAt L m (subPath path a.2)).isEmpty = args.isEmpty := by
          cases args <;> simp [List.zipIdx_cons]
        simp only [this]
      | op f =>
        dsimp only
        have := denArgs_gen (ρ := ρ) (ρ' := ρ') Prod.fst (fun p : Expr × _root_.Nat => p.1.uniqAt L m (subPath path p.2))
          args.zipIdx IH
          (fun p hp x hx => ⟨m x, by rw [hx, Expr.uniqAt],
            (h x (hA _ (List.fst_mem_of_mem_zipIdx hp) x (by rw [hx]; simp [Expr.written]))).1⟩)
          (fun p hp ps b hx => by
            have hmem := List.fst_mem_of_mem_zipIdx hp
            have hb : ∀ x ∈ ps ++ b.written, x ∈ N := fun x hx' => hA _ hmem x (by rw [hx]; simpa [Expr.written] using hx')
            refine ⟨b.uniqAt L (shadow ps m) (subPath (subPath path p.2) 0), by rw [hx, Expr.uniqAt], fun es => ?_⟩
            have h1 : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
            have h2 : sizeOf (Expr.lambda ps b) < sizeOf args := hx ▸ List.sizeOf_lt_of_mem hmem
            have hU' : UOk N L m (subPath (subPath path p.2) 0).length :=
              hU.mono (Nat.le_trans (subPath_length path p.2) (subPath_length _ 0))
            exact den_uniqAt hN hS b (fun x hx' => hb x (List.mem_append_right _ hx')) (hU'.shadow ps)
              (h.params hU hN ps (fun x hx' => hb x (List.mem_append_left _ hx')) _))
          (fun p _ hx hl => uniqAt_shape hx hl)
        rw [List.zipIdx_map_fst] at this
        exact congrArg f this
  | .bind b y s body, m, path, ρ, ρ', hE, hU, h => by
    have hy : y ∈ N := hE y (by simp [Expr.written])
    have hs : ∀ x ∈ s.written, x ∈ N := fun x hx => hE x (by simp [Expr.written, hx])
    have hb : ∀ x ∈ body.written, x ∈ N := fun x hx => hE x (by simp [Expr.written, hx])
    have hself : "$self" ∈ N := hS _ (by simp [specials])
    have hU0 : UOk N L m (subPath path 0).length := hU.mono (subPath_length _ _)
    have hU1 : UOk N L (shadow [y] m) (subPath path 1).length := (hU.mono (subPath_length _ _)).shadow [y]
    have hSd := den_uniqAt hN hS s hs hU0 h
    have hBd : ∀ u : U, M.den ((y, Meaning.exp fun _ => u) :: ρ) (body.uniqAt L (shadow [y] m) (subPath path 1)) =
        M.den ((y, Meaning.exp fun _ => u) :: ρ') body := fun u =>
      den_uniqAt hN hS body hb hU1
        (h.push hU hN [(y, Meaning.exp fun _ => u)] (by simpa using hy) (fun z _ => rfl))
    have hR : ∀ F u : U, M.den ((y, Meaning.exp fun _ => u) :: ("$self", Meaning.exp fun _ => F) :: ρ)
        (body.uniqAt L (shadow [y] m) (subPath path 1)) =
        M.den ((y, Meaning.exp fun _ => u) :: ("$self", Meaning.exp fun _ => F) :: ρ') body := fun F u =>
      den_uniqAt hN hS body hb hU1
        (h.push hU hN [(y, Meaning.exp fun _ => u), ("$self", Meaning.exp fun _ => F)]
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
          (fun z _ => by
            by_cases hzy : z = y
            · subst hzy; simp [shadow]
            · by_cases hzs : z = "$self"
              · subst hzs; simp [shadow, hU.special "$self" (by simp [specials])]
              · simp [shadow, hzy, hzs]))
    have hsel : ρ.lookup "SelectSeq" = ρ'.lookup "SelectSeq" := by
      have := (h "SelectSeq" (hS _ (by simp [specials]))).1
      rwa [hU.special _ (by simp [specials])] at this
    rw [Expr.uniqAt]
    cases b
    case select => rw [den, den]; simp only [hSd, hBd, hsel]
    all_goals
      by_cases hsa : s = .name "$any"
      · subst hsa
        have hm : m "$any" = "$any" := hU.special _ (by simp [specials])
        have hs'eq : (Expr.name "$any").uniqAt L m (subPath path 0) = .name "$any" := by rw [Expr.uniqAt, hm]
        have hS0 : M.den ρ (.name "$any") = M.den ρ' (.name "$any") := by rw [← hSd, hs'eq]
        rw [hs'eq]
        conv => lhs; rw [den]
        conv => rhs; rw [den]
        simp only [hBd, hR, hS0]
      · have hs' : s.uniqAt L m (subPath path 0) ≠ .name "$any" := fun he => by
          obtain ⟨z, rfl, hz⟩ := uniqAt_name_of he
          have hzN := hs z (by simp [Expr.written])
          have hlen := hN "$any" (hS _ (by simp [specials]))
          rcases hU.fresh z hzN with e | ⟨hl, _⟩
          · exact hsa (by rw [hz, e])
          · rw [← hz] at hl; omega
        rw [den, den] <;> first | exact hsa | exact hs' | simp only [hSd, hBd, hR]
  | .record fs, m, path, ρ, ρ', hE, hU, h => by
    have hF : (fs.zipIdx.map fun a => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))).map (M.den ρ ·.2) =
        fs.map (M.den ρ' ·.2) := by
      rw [List.map_map]
      refine map_zipIdx_eq fs _ _ fun p hp => ?_
      have hmem := List.fst_mem_of_mem_zipIdx hp
      have := sizeOf_mem_snd hmem
      exact den_uniqAt hN hS p.1.2 (fun x hx => hE x (by
        simp only [Expr.written]; exact List.mem_flatMap.2 ⟨p.1, hmem, hx⟩)) (hU.mono (subPath_length _ _)) h
    have hK : (fs.zipIdx.map fun a => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))).map Prod.fst = fs.map Prod.fst := by
      rw [List.map_map]
      exact map_zipIdx_eq fs _ _ fun p _ => rfl
    rw [uniqAt_record, den, den, denFields_eq, denFields_eq, hF]
    generalize fs.zipIdx.map (fun a => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))) = fs' at hK ⊢
    have hG : ∀ l : List (_root_.String × Expr), l.map (fun (k, _) => M.str k) = (l.map Prod.fst).map M.str :=
      fun l => by rw [List.map_map]; rfl
    simp only [hG, hK]
  | .recordSet fs, m, path, ρ, ρ', hE, hU, h => by
    have hF : (fs.zipIdx.map fun a => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))).map (M.den ρ ·.2) =
        fs.map (M.den ρ' ·.2) := by
      rw [List.map_map]
      refine map_zipIdx_eq fs _ _ fun p hp => ?_
      have hmem := List.fst_mem_of_mem_zipIdx hp
      have := sizeOf_mem_snd hmem
      exact den_uniqAt hN hS p.1.2 (fun x hx => hE x (by
        simp only [Expr.written]; exact List.mem_flatMap.2 ⟨p.1, hmem, hx⟩)) (hU.mono (subPath_length _ _)) h
    have hK : (fs.zipIdx.map fun a => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))).map Prod.fst = fs.map Prod.fst := by
      rw [List.map_map]
      exact map_zipIdx_eq fs _ _ fun p _ => rfl
    rw [uniqAt_recordSet, den, den, denFields_eq, denFields_eq, hF]
    generalize fs.zipIdx.map (fun a => (a.1.1, a.1.2.uniqAt L m (subPath path a.2))) = fs' at hK ⊢
    have hG : ∀ l : List (_root_.String × Expr), l.map (fun (k, _) => M.str k) = (l.map Prod.fst).map M.str :=
      fun l => by rw [List.map_map]; rfl
    simp only [hG, hK]
  | .except f us, m, path, ρ, ρ', hE, hU, h => by
    have hf := den_uniqAt hN hS f (path := subPath path 0) (fun x hx => hE x (by simp [Expr.written, hx]))
      (hU.mono (subPath_length _ _)) h
    have hat : "@" ∈ N := hS _ (by simp [specials])
    have hkN : ∀ u ∈ us, ∀ k ∈ u.1, ∀ x ∈ k.written, x ∈ N := fun u hu k hk x hx => hE x (by
      simp only [Expr.written, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨u, hu, Or.inl ⟨k, hk, hx⟩⟩)
    have hvN : ∀ u ∈ us, ∀ x ∈ u.2.written, x ∈ N := fun u hu x hx => hE x (by
      simp only [Expr.written, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨u, hu, Or.inr hx⟩)
    have hUs : (us.zipIdx.map fun u =>
        (u.1.1.zipIdx.map fun k => k.1.uniqAt L m (subPath (subPath path (u.2 + 1)) (k.2 + 1)),
          u.1.2.uniqAt L m (subPath (subPath path (u.2 + 1)) 0))).map (fun q =>
        (q.1.map (M.den ρ), fun old => M.den (("@", Meaning.exp fun _ => old) :: ρ) q.2)) =
        us.map fun q => (q.1.map (M.den ρ'), fun old => M.den (("@", Meaning.exp fun _ => old) :: ρ') q.2) := by
      rw [List.map_map]
      refine map_zipIdx_eq us _ _ fun u hu => ?_
      have hmem := List.fst_mem_of_mem_zipIdx hu
      have h1 := sizeOf_mem_fst hmem
      have h2 := sizeOf_mem_snd hmem
      simp only [Function.comp]
      congr 1
      · rw [List.map_map]
        refine map_zipIdx_eq u.1.1 _ _ fun k hk => ?_
        have hkm := List.fst_mem_of_mem_zipIdx hk
        have := List.sizeOf_lt_of_mem hkm
        exact den_uniqAt hN hS k.1 (hkN u.1 hmem k.1 hkm)
          (hU.mono (Nat.le_trans (subPath_length path _) (subPath_length _ _))) h
      · funext old
        exact den_uniqAt hN hS u.1.2 (hvN u.1 hmem)
          (hU.mono (Nat.le_trans (subPath_length path _) (subPath_length _ _)))
          (h.push hU hN [("@", Meaning.exp fun _ => old)] (by simpa using hat) (fun z _ => by
            by_cases hz : z = "@"
            · subst hz; simp [hU.special "@" (by simp [specials])]
            · simp [hz]))
    rw [uniqAt_except, den, den, denUpdates_eq, denUpdates_eq, hUs, hf]
  | .case arms o, m, path, ρ, ρ', hE, hU, h => by
    have hA : (arms.zipIdx.map fun a =>
        (a.1.1.uniqAt L m (subPath (subPath path a.2) 0), a.1.2.uniqAt L m (subPath (subPath path a.2) 1))).map
        (fun a => (M.den ρ a.1, M.den ρ a.2)) = arms.map fun a => (M.den ρ' a.1, M.den ρ' a.2) := by
      rw [List.map_map]
      refine map_zipIdx_eq arms _ _ fun a ha => ?_
      have hmem := List.fst_mem_of_mem_zipIdx ha
      have h1 := sizeOf_mem_fst hmem
      have h2 := sizeOf_mem_snd hmem
      simp only [Function.comp]
      rw [den_uniqAt hN hS a.1.1 (fun x hx => hE x (by
          simp only [Expr.written, List.mem_append, List.mem_flatMap]
          exact Or.inl ⟨a.1, hmem, Or.inl hx⟩))
          (hU.mono (Nat.le_trans (subPath_length path _) (subPath_length _ _))) h,
        den_uniqAt hN hS a.1.2 (fun x hx => hE x (by
          simp only [Expr.written, List.mem_append, List.mem_flatMap]
          exact Or.inl ⟨a.1, hmem, Or.inr hx⟩))
          (hU.mono (Nat.le_trans (subPath_length path _) (subPath_length _ _))) h]
    cases o with
    | none => rw [uniqAt_case]; simp only [Option.map_none]; rw [den, den, denArms_eq, denArms_eq, hA]
    | some o =>
      have ho := den_uniqAt hN hS o (path := subPath path arms.length) (fun x hx => hE x (by simp [Expr.written, hx]))
        (hU.mono (subPath_length _ _)) h
      rw [uniqAt_case]; simp only [Option.map_some]
      rw [den, den, denArms_eq, denArms_eq, hA, ho]
  | .letIn x ps d body, m, path, ρ, ρ', hE, hU, h => by
    have hx : x ∈ N := hE x (by simp [Expr.written])
    have hps : ∀ y ∈ ps, y ∈ N := fun y hy => hE y (by simp [Expr.written, hy])
    have hd : ∀ y ∈ d.written, y ∈ N := fun y hy => hE y (by simp [Expr.written, hy])
    have hb : ∀ y ∈ body.written, y ∈ N := fun y hy => hE y (by simp [Expr.written, hy])
    have hU0 : UOk N L (shadow ps m) (subPath path 0).length := (hU.mono (subPath_length _ _)).shadow ps
    have hdA : ∀ as, M.den (M.bindParams ps as ++ ρ) (d.uniqAt L (shadow ps m) (subPath path 0)) =
        M.den (M.bindParams ps as ++ ρ') d := fun as =>
      den_uniqAt hN hS d hd hU0 (h.params hU hN ps hps as)
    -- the body, where the operator is bound to anything
    obtain ⟨x', hx'⟩ : ∃ x', x' = if x ∈ specials then x else uniqName L path x := ⟨_, rfl⟩
    have hbody : ∀ μ : Meaning U, M.den ((x', μ) :: ρ) (body.uniqAt L (fun y => if y = x then x' else m y) (letPath path x)) =
        M.den ((x, μ) :: ρ') body := fun μ => by
      by_cases hsp : x ∈ specials
      · have hxx : x' = x := by rw [hx']; simp [hsp]
        have hm' : (fun y => if y = x then x' else m y) = shadow [x] m := funext fun y => by
          by_cases hy : y = x <;> simp [shadow, hy, hxx]
        rw [hm', hxx]
        exact den_uniqAt hN hS body hb ((hU.mono (by simp [letPath, String.length_append]; omega)).shadow [x])
          (h.push hU hN [(x, μ)] (by simpa using hx) (fun z _ => rfl))
      · have hxl : x' = uniqName L path x := by rw [hx']; simp [hsp]
        have s1 : ("/" : _root_.String).length = 1 := by decide
        have s2 : (".1" : _root_.String).length = 2 := by decide
        have hlen : L + path.length < x'.length := by
          rw [hxl]; simp [uniqName, String.length_append, String.length_pushn, s1]; omega
        have hU' : UOk N L (fun y => if y = x then x' else m y) (letPath path x).length := by
          refine ⟨fun y hy => ?_, fun t ht => ?_⟩
          · by_cases hyx : y = x
            · subst hyx
              simp only [ite_true]
              right
              refine ⟨by omega, ?_⟩
              rw [hxl]; simp [uniqName, letPath, String.length_append, String.length_pushn, s1, s2]; omega
            · simp only [hyx, ite_false]
              exact (hU.fresh y hy).imp_right fun ⟨a, b⟩ =>
                ⟨a, by simp [letPath, String.length_append, s1, s2]; omega⟩
          · have : t ≠ x := fun he => hsp (he ▸ ht)
            simp only [this, ite_false]; exact hU.special t ht
        exact den_uniqAt hN hS body hb hU' (h.ren hU hN hlen μ (fun y _ => rfl))
    have e : (Expr.letIn x ps d body).uniqAt L m path = .letIn x' ps (d.uniqAt L (shadow ps m) (subPath path 0))
        (body.uniqAt L (fun y => if y = x then x' else m y) (letPath path x)) := by
      subst hx'; rw [Expr.uniqAt]
    rw [e, den, den]
    by_cases hp : ps.isEmpty
    · simp only [hp, ite_true]
      have hp0 : ps = [] := List.isEmpty_iff.1 hp
      subst hp0
      rw [show M.den ρ (d.uniqAt L (shadow [] m) (subPath path 0)) = M.den ρ' d from by
        simpa [bindParams] using hdA []]
      exact hbody _
    · simp only [hp, Bool.false_eq_true, ite_false]
      rw [show (fun as => M.den (M.bindParams ps as ++ ρ) (d.uniqAt L (shadow ps m) (subPath path 0))) =
        fun as => M.den (M.bindParams ps as ++ ρ') d from funext hdA]
      exact hbody _
termination_by e => sizeOf e
decreasing_by all_goals (subst_vars; simp_wf; omega)

/-- Each `LET` written under a name of its own means what it meant, in any scope. -/
theorem den_uniq (e : Expr) (ρ : Scope U) : M.den ρ e.uniq = M.den ρ e :=
  den_uniqAt (N := specials ++ e.written) (fun _ hx => written_short hx) (fun _ hs => List.mem_append_left _ hs) e
    (m := id) (path := "") (fun _ hx => List.mem_append_right _ hx)
    ⟨fun _ _ => Or.inl rfl, fun _ _ => rfl⟩ (URel.id _ ρ)

end Manyanlib.Ref.Spec.Model
