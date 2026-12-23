import Manyanlib.Ref.Temporal
import Manyanlib.Ref.Spec.Temporal

/-!
# `-+->` and `\EE`, as *Specifying Systems* defines them

Trusted: these definitions say what the two operators mean, as the user
approved them; a change to one needs a new approval. `TSat` does not read
the operators: `While.check` (`OpenCheck.lean`) decides `-+->`, and
`\EE` is not decided yet.

Both quantify over behaviors, which here are sequences of `Behaving`
states: each variable given, in order, each value as ref writes it (in
canonical form). `State` also holds lists that are no state of TLA⁺,
which must not be witnesses.

`TSat` calls a part that has no value not true, so both say something
only of formulas whose atoms have values, as `toLtl_sat` does (`Valued`).
-/
namespace Manyanlib.Ref

/-- A state of the variables `vars`. -/
def State.Of (vars : List String) (s : State) : Prop :=
  s.map (·.1) = vars ∧ s.canonical = true ∧ s.apart = true

/-!
## `F -+-> G`

§16.2.4: "we define a formula H to be true for a finite prefix ρ of a
behavior σ iff H is true for some (infinite) behavior that extends ρ. (In
particular, H is true of the empty prefix iff H satisfies some behavior.)
Then F -+-> G is defined to be true for a behavior σ iff (i) F => G is
true for σ and (ii) for every finite prefix ρ of σ, if F is true for ρ
then G is true for the prefix of σ that is one state longer than ρ."
-/

/-- `H` is true of the first `n` states of `σ`: the book's `PrefixSat(n, H)`. -/
def PrefixSat (c : Ctx) (ρ : Env) (H : Expr) (depth n : Nat) (σ : Nat → State) : Prop :=
  ∃ τ : Nat → State, (∀ k, State.Of c.w.vars (τ k)) ∧ (∀ i < n, τ i = σ i) ∧ TSat c ρ H depth τ

/-- `σ |= F -+-> G`. -/
def WhilePlus (c : Ctx) (ρ : Env) (F G : Expr) (depth : Nat) (σ : Nat → State) : Prop :=
  (TSat c ρ F depth σ → TSat c ρ G depth σ) ∧ ∀ n, PrefixSat c ρ F depth n σ → PrefixSat c ρ G depth (n + 1) σ

/-!
## `\EE h : F`

Lamport, *The Temporal Logic of Actions*, §8.2: "we must define ∃x : F to
be satisfied by a behavior σ iff we can obtain a behavior that satisfies F
by first adding stuttering and then changing the values of x", formula
(49): `σ[[∃x : F]] ≜ ∃ρ, τ : (♮σ = ♮ρ) ∧ (ρ =x τ) ∧ τ[[F]]`, where `♮σ`
(48) is `σ` without its stuttering steps, but for a last one that goes on
forever.

*Specifying Systems* §16.2.4 says the same in words ("σ can be obtained
from τ (or vice-versa) by adding and/or removing stuttering steps and
changing the values assigned to x"), but its formula `σ ∼x τ` (p. 316)
removes only the steps that leave `x` unchanged too, so `τ` could not take
a step that changes only `x`. This follows (49), which the user chose; the
book's formula is read as a slip (`lean/README.md`).
-/

/-- `σ` is `τ` with stuttering steps added: each state of `τ` in turn, each
one or more times, finitely many. (`f` is unbounded: a behavior that ends
stuttering forever stretches a `τ` that repeats its last state forever,
as `♮` keeps it.) -/
def Stretches {S : Type _} (σ τ : Nat → S) : Prop :=
  ∃ f : Nat → Nat, f 0 = 0 ∧ (∀ k, f (k + 1) = f k ∨ f (k + 1) = f k + 1) ∧
    (∀ n, ∃ k, f k = n) ∧ ∀ k, σ k = τ (f k)

/-- `♮σ = ♮ρ`: both are one behavior with stuttering steps added. -/
def StutterEq {S : Type _} (σ ρ : Nat → S) : Prop := ∃ τ, Stretches σ τ ∧ Stretches ρ τ

/-- `σ |= \EE h : F`, `σ` a behavior of the variables of `w`, which `h` is
none of; `F` is read with `h` a variable too. -/
def Hidden (O : Oracle) (w : World) (n : Nat) (ρ : Env) (h : String) (F : Expr) (depth : Nat)
    (σ : Nat → State) : Prop :=
  ∃ (r : Nat → State) (v : Nat → Val), StutterEq σ r ∧
    (∀ k, State.Of (w.vars ++ [h]) (r k ++ [(h, v k)])) ∧
    TSat (tie O { w with vars := w.vars ++ [h] } n) ρ F depth fun k => r k ++ [(h, v k)]

/-!
## The same, of a model's behaviors

What the two operators mean of a behavior of a model, its formulas read
by `tden`. A behavior's states give each name but the variables `vars`
`default`, as a specification's do (`modelInit`).
-/
namespace Spec.Model
universe u
variable {U : Type u} (M : Model U)

/-- A state of the variables `vars`. -/
def StateOf (vars : List _root_.String) (s : _root_.String → U) : Prop := ∀ x ∉ vars, s x = M.default

/-- `H` is true of the first `n` states of `σ`. -/
def PrefixSat (vars : List _root_.String) (ρ : Scope U) (τs : TScope U) (H : Expr) (n : _root_.Nat) (σ : Behavior U) : Prop :=
  ∃ τ : Behavior U, (∀ k, M.StateOf vars (τ k)) ∧ (∀ i < n, τ i = σ i) ∧ M.tden ρ τs H τ

/-- `σ |= F -+-> G`. -/
def WhilePlus (vars : List _root_.String) (ρ : Scope U) (τs : TScope U) (F G : Expr) (σ : Behavior U) : Prop :=
  (M.tden ρ τs F σ → M.tden ρ τs G σ) ∧
    ∀ n, M.PrefixSat vars ρ τs F n σ → M.PrefixSat vars ρ τs G (n + 1) σ

/-- `σ |= \EE h : F`, `σ` a behavior of the variables `vars`, which `h` is
none of; `F` is read with `h` a variable too, so neither scope binds it. -/
def Hidden (vars : List _root_.String) (ρ : Scope U) (τs : TScope U) (h : _root_.String) (F : Expr)
    (σ : Behavior U) : Prop :=
  ∃ (r : Behavior U) (v : _root_.Nat → U), StutterEq σ r ∧ (∀ k, M.StateOf vars (r k)) ∧
    M.tden ρ τs F fun k x => if x = h then v k else r k x

end Spec.Model
end Manyanlib.Ref
