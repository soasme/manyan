/-!
# TLAPS's object logic

The trusted core of ref: TLA⁺'s constant operators as TLAPS's Isabelle/TLA+
has them (tlaplus/tlapm, `isabelle/PredicateLogic.thy`, `SetTheory.thy`,
`Functions.thy`), ported line by line. Each axiom names its source.

Isabelle/TLA+ has one sort `c` of values; a formula is a value, and it
holds when it equals `TRUE`. Here a `Model` is a type `U` of values with
the constants and axioms of those theories; `⊨ A` is `A = TRUE`. Meta-level
`P(t)` premises read as `⊨ P t`, `A ⟹ FALSE` as `¬ ⊨ A`, and `t ≡ u` as
Lean's equality. Nothing else is assumed: ref's answers are claims about
every model.
-/
namespace Ref.Spec

structure Model where
  U : Type
  -- PredicateLogic.thy
  eq : U → U → U
  TRUE : U
  FALSE : U
  cond : U → U → U → U
  Choice : (U → U) → U
  refl : ∀ a, eq a a = TRUE
  eq_reflection : ∀ t u, eq t u = TRUE → t = u
  falseE : FALSE ≠ TRUE
  condI : ∀ A t e, (A = TRUE → cond A t e = t) ∧ (A ≠ TRUE → cond A t e = e)
  eqBoolean : ∀ x y, eq x y ≠ TRUE → eq x y = FALSE
  chooseI : ∀ (P : U → U) t, P t = TRUE → P (Choice P) = TRUE
  -- SetTheory.thy
  mem : U → U → U
  emptyset : U
  SUBSET : U → U
  UNION : U → U
  subsetOf : U → (U → U) → U
  setOfAll : U → (U → U) → U
  infinity : U
  -- Functions.thy
  Fcn : U → (U → U) → U
  DOMAIN : U → U
  fapply : U → U → U
  FuncSet : U → U → U
  -- IntegerArithmetic.thy, IntegerDivision.thy: defined only of integers
  -- (`⟦a ∈ Int; b ∈ Int⟧ ⟹ a + b ≡ …`), so constants with conditional axioms
  addint : U → U → U
  multint : U → U → U
  leq : U → U → U
  div : U → U → U

namespace Model
variable (M : Model)

/-! ## Connectives, from `IF` (PredicateLogic.thy) -/

def holds (A : M.U) : Prop := A = M.TRUE
def not (A : M.U) : M.U := M.cond A M.FALSE M.TRUE
def conj (A B : M.U) : M.U := M.cond A (M.cond B M.TRUE M.FALSE) M.FALSE
def disj (A B : M.U) : M.U := M.cond A M.TRUE (M.cond B M.TRUE M.FALSE)
def imp (A B : M.U) : M.U := M.cond A (M.cond B M.TRUE M.FALSE) M.TRUE
def iff (A B : M.U) : M.U := M.conj (M.imp A B) (M.imp B A)
def Ex (P : M.U → M.U) : M.U := M.eq (P (M.Choice fun x => M.eq (P x) M.TRUE)) M.TRUE
def All (P : M.U → M.U) : M.U := M.not (M.Ex fun x => M.not (P x))
def boolify (x : M.U) : M.U := M.cond x M.TRUE M.FALSE
def isBool (x : M.U) : M.U := M.eq (M.boolify x) x

/-! ## Sets (SetTheory.thy) -/

def notin (a S : M.U) : M.U := M.not (M.mem a S)
def upair (a b : M.U) : M.U :=
  M.setOfAll (M.SUBSET (M.SUBSET M.emptyset)) fun x => M.cond (M.eq x M.emptyset) a b
def union (A B : M.U) : M.U := M.UNION (M.upair A B)
def addElt (a A : M.U) : M.U := M.union (M.upair a a) A
def bEx (A : M.U) (P : M.U → M.U) : M.U := M.Ex fun x => M.conj (M.mem x A) (P x)
def bAll (A : M.U) (P : M.U → M.U) : M.U := M.All fun x => M.imp (M.mem x A) (P x)
def bChoose (A : M.U) (P : M.U → M.U) : M.U := M.Choice fun x => M.conj (M.mem x A) (P x)
def subset (A B : M.U) : M.U := M.bAll A fun x => M.mem x B
def inter (A B : M.U) : M.U := M.subsetOf A fun x => M.mem x B
def setminus (A B : M.U) : M.U := M.subsetOf A fun x => M.notin x B

/-! ## Functions (Functions.thy) -/

def isAFcn (f : M.U) : M.U := M.eq f (M.Fcn (M.DOMAIN f) fun x => M.fapply f x)

/-! ## Integers (Integers.thy): some structure the extended Peano axioms
describe, chosen -/

def ExtendedPeano (I N Z sc cp : M.U) : M.U :=
  M.conj (M.mem Z N) <|
  M.conj (M.mem sc (M.FuncSet N N)) <|
  M.conj (M.bAll N fun n => M.not (M.eq (M.fapply sc n) Z)) <|
  M.conj (M.bAll N fun m => M.bAll N fun n => M.imp (M.eq (M.fapply sc m) (M.fapply sc n)) (M.eq m n)) <|
  M.conj (M.bAll (M.SUBSET N) fun S =>
    M.imp (M.conj (M.mem Z S) (M.bAll S fun n => M.mem (M.fapply sc n) S)) (M.subset N S)) <|
  M.conj (M.mem cp (M.FuncSet I I)) <|
  M.conj (M.eq I (M.union N (M.setOfAll N fun n => M.fapply cp n))) <|
  M.conj (M.eq (M.fapply cp Z) Z) <|
  M.conj (M.bAll N fun k => M.imp (M.mem (M.fapply cp k) N) (M.eq k Z)) <|
  M.conj (M.bAll I fun k => M.bAll I fun l => M.imp (M.eq (M.fapply cp k) (M.fapply cp l)) (M.eq k l))
    (M.bAll I fun k => M.eq (M.fapply cp (M.fapply cp k)) k)

def Succ : M.U := M.Choice fun sc => M.Ex fun cp => M.Ex fun I => M.Ex fun N => M.Ex fun Z =>
  M.ExtendedPeano I N Z sc cp
def Nat : M.U := M.DOMAIN M.Succ
def zero : M.U := M.Choice fun Z => M.Ex fun cp => M.Ex fun I => M.ExtendedPeano I M.Nat Z M.Succ cp
def intCplt : M.U := M.Choice fun cp => M.Ex fun I => M.ExtendedPeano I M.Nat M.zero M.Succ cp
def Int : M.U := M.DOMAIN M.intCplt
def uminus (z : M.U) : M.U := M.fapply M.intCplt z
def succ : M.U := M.Fcn M.Int fun a =>
  M.cond (M.mem a M.Nat) (M.fapply M.Succ a)
    (M.uminus (M.bChoose M.Nat fun m => M.eq a (M.uminus (M.fapply M.Succ m))))
def pred : M.U := M.Fcn M.Int fun a => M.bChoose M.Int fun b => M.eq a (M.fapply M.succ b)
def one : M.U := M.fapply M.succ M.zero
def int_primrec (S base : M.U) (pstep nstep : M.U → M.U → M.U → M.U) : M.U :=
  M.bChoose (M.FuncSet M.Int S) fun f =>
    M.conj (M.eq (M.fapply f M.zero) base) <|
    M.conj (M.bAll M.Nat fun n => M.eq (M.fapply f (M.fapply M.succ n))
      (pstep n (M.fapply f n) (M.fapply f (M.uminus n))))
    (M.bAll M.Nat fun n => M.eq (M.fapply f (M.uminus (M.fapply M.succ n)))
      (nstep n (M.fapply f n) (M.fapply f (M.uminus n))))

/-! ## Arithmetic (IntegerArithmetic.thy, IntegerDivision.thy) -/

def pr_addint (a : M.U) : M.U :=
  M.int_primrec M.Int a (fun _ x _ => M.fapply M.succ x) (fun _ _ y => M.fapply M.pred y)
def subint (a b : M.U) : M.U := M.addint a (M.uminus b)
def pr_multint (a : M.U) : M.U :=
  M.int_primrec M.Int M.zero (fun _ x _ => M.addint x a) (fun _ _ y => M.subint y a)
def less (a b : M.U) : M.U := M.conj (M.leq a b) (M.not (M.eq a b))
def intvl (i j : M.U) : M.U := M.subsetOf M.Int fun k => M.conj (M.leq i k) (M.leq k j)
def mod (a b : M.U) : M.U := M.subint a (M.multint b (M.div a b))

end Model

/-- The axioms of TLAPS's object logic that mention its defined
operators, each from its source. -/
structure Model.Axioms (M : Model) : Prop where
  -- PredicateLogic.thy
  eqTrueI : ∀ A, M.holds A → M.holds (M.eq A M.TRUE)
  choose_det : ∀ P Q : M.U → M.U, (∀ x, M.holds (M.iff (P x) (Q x))) → M.Choice P = M.Choice Q
  -- SetTheory.thy
  inIsBool : ∀ x A, M.holds (M.isBool (M.mem x A))
  extension : ∀ A B, M.holds (M.iff (M.eq A B) (M.All fun x => M.iff (M.mem x A) (M.mem x B)))
  UNION : ∀ A S, M.holds (M.iff (M.mem A (M.UNION S)) (M.bEx S fun B => M.mem A B))
  SUBSET : ∀ A S, M.holds (M.iff (M.mem A (M.SUBSET S)) (M.bAll A fun x => M.mem x S))
  setOfAll : ∀ y S e, M.holds (M.iff (M.mem y (M.setOfAll S e))
    (M.Ex fun x => M.conj (M.mem x S) (M.eq y (e x))))
  subsetOf : ∀ y S P, M.holds (M.iff (M.mem y (M.subsetOf S P)) (M.conj (M.mem y S) (P y)))
  infinity : M.holds (M.conj (M.mem M.emptyset M.infinity)
    (M.bAll M.infinity fun x => M.mem (M.union (M.addElt x M.emptyset) x) M.infinity))
  foundation : ∀ A, M.holds (M.disj (M.eq A M.emptyset)
    (M.bEx A fun x => M.bAll x fun y => M.notin y A))
  -- Functions.thy
  DOMAIN : ∀ S e, M.holds (M.eq (M.DOMAIN (M.Fcn S e)) S)
  fapply : ∀ v S e, M.holds (M.mem v S) → M.holds (M.eq (M.fapply (M.Fcn S e) v) (e v))
  fcnIsAFcn : ∀ S e, M.holds (M.isAFcn (M.Fcn S e))
  fcnEqual : ∀ f g, M.holds (M.isAFcn f) → M.holds (M.isAFcn g) → M.holds (M.eq (M.DOMAIN f) (M.DOMAIN g)) →
    M.holds (M.bAll (M.DOMAIN g) fun x => M.eq (M.fapply f x) (M.fapply g x)) → f = g
  FuncSet : ∀ f S T, M.holds (M.iff (M.mem f (M.FuncSet S T))
    (M.conj (M.isAFcn f) (M.conj (M.eq (M.DOMAIN f) S) (M.bAll S fun x => M.mem (M.fapply f x) T))))
  -- IntegerArithmetic.thy, IntegerDivision.thy: the conditional definitions
  addint_def : ∀ a b, M.holds (M.mem a M.Int) → M.holds (M.mem b M.Int) → M.addint a b = M.fapply (M.pr_addint a) b
  multint_def : ∀ a b, M.holds (M.mem a M.Int) → M.holds (M.mem b M.Int) → M.multint a b = M.fapply (M.pr_multint a) b
  int_leq_def : ∀ a b, M.holds (M.mem a M.Int) → M.holds (M.mem b M.Int) → M.leq a b = M.mem (M.subint b a) M.Nat
  int_div_def : ∀ a b, M.holds (M.mem a M.Int) → M.holds (M.mem b M.Int) →
    M.div a b = M.bChoose M.Int fun q => M.bEx (M.intvl M.zero (M.subint b M.one)) fun r =>
      M.eq a (M.addint (M.multint b q) r)

end Ref.Spec
