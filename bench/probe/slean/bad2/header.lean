import Lean
open Lean Elab Command in
elab "#assert_axioms " ids:ident+ : command => do
  for id in ids do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
    unless bad.isEmpty do throwErrorAt id "{n} rests on {bad.toList}"
