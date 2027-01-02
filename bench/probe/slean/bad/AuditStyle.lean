import Lean
open Lean Elab Command in
elab "#assert_axioms " ids:ident+ : command => do
  for id in ids do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
    unless bad.isEmpty do throwErrorAt id "{n} rests on {bad.toList}"

theorem fine : 1 + 1 = 2 := rfl
theorem with_sorry : 1 = 2 := sorry
axiom bad : False
theorem with_axiom : 1 = 2 := bad.elim
def impl : Nat := 1
@[implemented_by impl] def g : Nat := 0
theorem uses_impl : g = 1 := by native_decide
theorem uses_native : (10 : Nat) + 10 = 20 := by native_decide
#assert_axioms fine
#assert_axioms with_sorry
#assert_axioms with_axiom
#assert_axioms uses_native
#assert_axioms uses_impl
