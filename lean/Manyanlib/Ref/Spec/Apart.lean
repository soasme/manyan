import Manyanlib.Ref.Spec.Tuples
import Manyanlib.Ref.Spec.Rep
import Manyanlib.Ref.Canon
import Manyanlib.Ref.Choice

/-!
# Values ref tells apart that no model does

`""` and `<<>>` are one value in every model: a string is the sequence of
its characters (`str_empty_eq`). ref leaves `"" = <<>>` open, so a function
of the two, `"" :> 0 @@ <<>> :> 1`, is a value of ref's every model maps
one element of twice. So no model tells apart every two values ref does
(`not_all_wf`): a theorem that took it would say nothing. The theorems
take none: each value they read is one every model has (`wf_of_apart`,
`genStates_ok`, `run_ok`).
-/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U} (h : M.Axioms)
include h

/-- `""` is `<<>>`, in every model. -/
theorem str_empty_eq (ι : _root_.String → U) : M.str "" = M.ofVal ι (.fcn []) := by
  rw [ofVal_fcn]
  show M.tuple [] = _
  rw [tuple_eq h, seqOf]
  congr 1
  apply ext h; intro x
  rw [holds_mem_seqDom h, holds_mem_enum h]; simp

/-- No model tells apart every two values ref tells apart. -/
theorem not_all_wf (ι : _root_.String → U) : ¬ ∀ v, Ground v → Canon v → M.Wf ι v := by
  intro hW
  have := hW (.fcn [(.str "", .int 0), (.fcn [], .int 1)]) ?_ ?_
  · rw [Wf] at this
    have hn := this.2
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false] at hn
    exact hn.1 (by rw [← str_empty_eq h ι]; rw [ofVal])
  · refine .fcn ?_ ?_ ?_
    · intro p hp; simp at hp; rcases hp with rfl | rfl
      · exact .str _
      · exact .fcn (by simp) (by simp) (by simp)
    · intro p hp; simp at hp; rcases hp with rfl | rfl <;> exact .int _
    · intro p hp q hq e; simp at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all [Feq, Val.feq]
  · refine .fcn ?_ ?_ ?_
    · intro p hp; simp at hp; rcases hp with rfl | rfl
      · exact .str _
      · exact .fcn (by simp) (by simp) (by simp)
    · intro p hp; simp at hp; rcases hp with rfl | rfl <;> exact .int _
    · have c1 : (Val.str "").code = [2, -1] := by simp [Val.code, Val.ground, Val.enc]
      have c2 : (Val.fcn []).code = [5, -1] := by simp [Val.code, Val.ground, Val.enc]
      simp [Before, c1, c2]; decide

end Manyanlib.Ref.Spec.Model
