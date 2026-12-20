import Manyanlib.Ref.Spec.Free

/-!
# Parameters bound to arguments fit to their number

`bindParams` pads missing arguments with `default` and drops extra ones:
what `fitArgs` does, so a definition's meaning ignores what it would drop
(`bindParams_fit`), and its parameters, read as arguments, are the
arguments fit to their number (`denArgs_params`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

variable (M) in
/-- How `bindParams` binds one argument. -/
def argBind : Arg U → Meaning U
  | .exp e => .exp e
  | .op f => .op fun bs => f (bs.map (Arg.toExp M))

variable (M) in
/-- The arguments `as` padded to `k` with `default`. -/
def padded (k : _root_.Nat) (as : List (Arg U)) : List (Arg U) :=
  as ++ List.replicate (k - as.length) (Arg.exp fun _ => M.default)

theorem bindParams_eq (ps : List _root_.String) (as : List (Arg U)) :
    M.bindParams ps as = ps.zip ((M.padded ps.length as).map M.argBind) := by
  unfold bindParams padded argBind; rfl

theorem length_padded (k : _root_.Nat) (as : List (Arg U)) : k ≤ (M.padded k as).length := by
  unfold padded; simp; omega

omit M in
theorem lookup_zip_get {α} : ∀ {ps : List _root_.String} {l : List α} (i : _root_.Nat) (hi : i < ps.length)
    (hl : i < l.length), ps.Nodup → (ps.zip l).lookup ps[i] = some l[i]
  | [], _, _, hi, _, _ => absurd hi (by simp)
  | _ :: _, [], _, _, hl, _ => absurd hl (by simp)
  | p :: ps, a :: l, 0, _, _, _ => by simp [List.lookup]
  | p :: ps, a :: l, i + 1, hi, hl, hnd => by
    have hi' : i < ps.length := by simpa using hi
    have hl' : i < l.length := by simpa using hl
    have hne : (ps[i] == p) = false := beq_false_of_ne fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.getElem_mem _)
    show List.lookup ps[i] ((p, a) :: ps.zip l) = some l[i]
    rw [List.lookup, hne]
    exact lookup_zip_get i hi' hl' (List.nodup_cons.1 hnd).2

/-- A parameter, read: its argument's value, `default` where it is an
operator or missing. -/
theorem den_param {ρ : Scope U} {ps : List _root_.String} {as : List (Arg U)} (hnd : ps.Nodup)
    (i : _root_.Nat) (hi : i < ps.length) :
    M.den (M.bindParams ps as ++ ρ) (.name ps[i]) =
      Arg.toExp M ((M.padded ps.length as)[i]'(Nat.lt_of_lt_of_le hi (length_padded _ _))) := by
  have hl : i < ((M.padded ps.length as).map M.argBind).length := by
    simpa using Nat.lt_of_lt_of_le hi (length_padded (M := M) ps.length as)
  have hk : ps[i] ∈ (M.bindParams ps as).map (·.1) := by rw [bindParams_keys]; exact List.getElem_mem _
  rw [den, lookup_app_mem hk, bindParams_eq, lookup_zip_get i hi hl hnd]
  simp only [List.getElem_map]
  generalize (M.padded ps.length as)[i]'(Nat.lt_of_lt_of_le hi (length_padded _ _)) = a
  cases a <;> rfl

/-- Bound to the arguments fit to their number, parameters are bound as
to the arguments. -/
theorem bindParams_fit (ps : List _root_.String) (as : List (Arg U)) :
    M.bindParams ps (M.fitArgs ps.length as) = M.bindParams ps as := by
  rw [bindParams_eq, bindParams_eq]
  have hf : (M.fitArgs ps.length as).length = ps.length := by unfold fitArgs; simp; omega
  apply List.ext_getElem
  · have h1 := length_padded (M := M) ps.length (M.fitArgs ps.length as)
    have h2 := length_padded (M := M) ps.length as
    simp only [List.length_zip, List.length_map]; omega
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_map]
    have hi : i < ps.length := by simp at h1; omega
    congr 2
    simp only [padded]
    rw [List.getElem_append_left (by rw [hf]; exact hi)]
    simp only [fitArgs, List.getElem_take]

/-- A parameter name read as an argument: its value, as `denArgs` reads
a name bound to a value. -/
theorem denArgs_names (ρ : Scope U) : ∀ qs : List _root_.String,
    (∀ q ∈ qs, ∃ e, ρ.lookup q = some (.exp e)) → M.denArgs ρ (qs.map .name) = qs.map fun q => .exp (M.den ρ (.name q))
  | [], _ => by simp [denArgs]
  | q :: qs, h => by
    obtain ⟨e, he⟩ := h q (.head _)
    rw [List.map_cons, denArgs, denArgs_names ρ qs fun q' hq' => h q' (.tail _ hq')]
    simp [he]

/-- Parameters `qs`, bound to values and read as arguments: the values fit
to their number. -/
theorem denArgs_params {ρ : Scope U} {qs : List _root_.String} (hnd : qs.Nodup) (es : List (Exp U)) :
    M.denArgs (M.bindParams qs (es.map .exp) ++ ρ) (qs.map .name) = M.fitArgs qs.length (es.map .exp) := by
  have hexp : ∀ i (hi : i < (M.padded qs.length (es.map .exp)).length),
      ∃ e, (M.padded qs.length (es.map .exp))[i] = .exp e := fun i hi => by
    unfold padded at hi ⊢
    by_cases ha : i < (es.map Arg.exp).length
    · rw [List.getElem_append_left ha]; simp
    · rw [List.getElem_append_right (by omega)]; simp
  rw [denArgs_names _ qs fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hl : i < (M.padded qs.length (es.map .exp)).length := Nat.lt_of_lt_of_le hi (length_padded _ _)
    have hk : qs[i] ∈ (M.bindParams qs (es.map .exp)).map (·.1) := by rw [bindParams_keys]; exact List.getElem_mem _
    obtain ⟨e, he⟩ := hexp i hl
    refine ⟨e, ?_⟩
    rw [lookup_app_mem hk, bindParams_eq, lookup_zip_get i hi (by simpa using hl) hnd]
    simp [he, argBind]]
  apply List.ext_getElem
  · simp [fitArgs]; omega
  · intro i h1 h2
    simp only [List.getElem_map]
    have hi : i < qs.length := by simpa using h1
    rw [den_param hnd i hi]
    have hl : i < (M.padded qs.length (es.map .exp)).length := Nat.lt_of_lt_of_le hi (length_padded _ _)
    obtain ⟨e, he⟩ := hexp i hl
    rw [he]
    simp only [fitArgs, List.getElem_take]
    unfold padded at he
    exact he.symm

end Manyanlib.Ref.Spec.Model
