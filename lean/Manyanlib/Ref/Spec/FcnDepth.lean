import Manyanlib.Ref.Spec.Fragment

/-!
# Depth of a recursive function's representation: what is asked, stated before any proof

`EnvRep.fcn` carries `FcnRep M ι w N L F` (Fragment.lean), which covers applications below depth `N` only.
`EnvRep.raise` moves an environment to the deeper depth the ENABLED search uses, and is missing for an
environment that holds a recursive function (`PrimedEnabledRecIn`, `PrimedEnabledRecCall`).

Route A asked for depth monotonicity upward. The statements are below, as `Prop`s; `FcnRep.monoUp_vacuous`
shows the first of them cannot be proved, since it would make every `FcnRep` true.
The evaluator's own monotonicity in its depth is `sem_mono` (Mono.lean); `FcnRep.mono`, `OpMeans.mono`,
`EnvRep.mono`, `DefsRep.mono` (Fragment.lean) already go downward (`N' ≤ N`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} (M : Model U) (ι : _root_.String → U)

/-- Route A, `FcnRep.mono` upward: `FcnRep ... N L F` implies `FcnRep ... K L F` for every `K ≥ N`. -/
def FcnRep.MonoUp : Prop :=
  ∀ (w : World) (N K : _root_.Nat) (L : Val) (F : U), N ≤ K → FcnRep M ι w N L F → FcnRep M ι w K L F

/-- Route A, `EnvRep.mono` upward. -/
def EnvRep.MonoUp : Prop :=
  ∀ (θ : Kinds) (Δ : Env) (w : World) (N K : _root_.Nat) (O R : List _root_.String) (ρ : Env) (ρ' : Scope U),
    N ≤ K → EnvRep M ι θ Δ w N O R ρ ρ' → EnvRep M ι θ Δ w K O R ρ ρ'

/-- Route A, `OpMeans.mono` upward. -/
def OpMeans.MonoUp : Prop :=
  ∀ (θ : Kinds) (Δ : Env) (N K : _root_.Nat) (ps : List _root_.String) (ks : List Bool) (d : Expr) (OB : List _root_.String)
    (ρ₀ : Env) (ρ₀' : Scope U) (O₀ R₀ : List _root_.String) (G : List (Arg U) → Exp U),
    N ≤ K → OpMeans M ι θ Δ N ps ks d OB ρ₀ ρ₀' O₀ R₀ G → OpMeans M ι θ Δ K ps ks d OB ρ₀ ρ₀' O₀ R₀ G

/-- `FcnRep` at depth `0` holds of every function. -/
theorem FcnRep.zero (w : World) (L : Val) (F : U) : FcnRep M ι w 0 L F :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

/-- Route A's `FcnRep.mono` upward cannot be proved: it would make `FcnRep` true at every depth of every
function, whatever it is. -/
theorem FcnRep.monoUp_vacuous (hm : FcnRep.MonoUp M ι) (w : World) (K : _root_.Nat) (L : Val) (F : U) :
    FcnRep M ι w K L F :=
  hm w 0 K L F (Nat.zero_le _) (FcnRep.zero M ι w L F)

end Manyanlib.Ref.Spec.Model
