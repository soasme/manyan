import Manyanlib.Ref.Spec.FlatCheck
import Manyanlib.Ref.Spec.Module
import Manyanlib.Ref.Spec.Correct
import Manyanlib.Ref.Spec.Facts

/-! Specifying Systems §17.8's point, pinned on `modSem`: an `ENABLED` of an
instantiated module has its own primed variables, apart from those of an
argument passed to it. With

    ---- MODULE N ----
    VARIABLE q
    Try(A) == ENABLED (q' = 1 /\ A)
    ====
    VARIABLE q
    INSTANCE N
    Goal == Try(q' = 2)

`Goal` is TRUE. Substituting first would give `ENABLED (q' = 1 /\ q' = 2)`. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} (M : Model U)

def tryN : Module :=
  { name := "N", vars := ["q"], defs := [("Try", ["A"],
      .op "ENABLED" [.op "/\\" [.op "=" [.op "'" [.name "q"], .int 1], .name "A"]])] }

def tryM : Module :=
  { name := "M", vars := ["q"], instances := [{ name := "", module := "N", substs := [] }],
    defs := [("Goal", [], .op "Try" [.op "=" [.op "'" [.name "q"], .int 2]])] }

/-- `tryN` as its instance reads it: `q` is `q^2` under the `ENABLED`. -/
def tryN' : Module :=
  { tryN with defs := [("Try", ["A"],
      .op "ENABLED" [.op "/\\" [.op "=" [.op "'" [.name "q^2.N"], .int 1], .name "A"]])] }

theorem twin_tryN : twinMod [tryN] 1 tryN = tryN' := by with_unfolding_all rfl

/-- `Try`'s body in the twin. -/
def tryBody : Expr :=
  .op "ENABLED" [.op "/\\" [.op "=" [.op "'" [.name "q^2.N"], .int 1], .name "A"]]

theorem seq_tryN' (σ : Scope U) : M.definedSeq [tryN] 1 tryN' σ =
    [(true, "Try", .op (M.opOf σ "Try" ["A"] tryBody))] := by
  have h8 : units tryN' = [.inl ("Try", ["A"], tryBody)] := by
    rw [units_plain (rfl : tryN'.instances = [])]; rfl
  have h6 : tryN'.extends_ = [] := rfl
  have h7 : tryN'.locals = [] := rfl
  rw [definedSeq]
  simp [extWith, h6, h7, h8]

/-- What `N`'s `q` means in `M`. -/
noncomputable def tryScope : Scope U := ("q", M.substMeaning 0 M.preludeScope (.name "q")) :: M.preludeScope

/-- `Try`, as `M` reads it. -/
noncomputable def tryOp : Meaning U := .op (M.opOf (M.tryScope) "Try" ["A"] tryBody)

theorem seq_tryM : M.definedSeq [tryN] 2 tryM M.preludeScope =
    [(true, "Goal", .exp (M.den (("Try", M.tryOp) :: M.preludeScope)
        (.op "Try" [.op "=" [.op "'" [.name "q"], .int 2]]))),
      (true, "Try", M.tryOp)] := by
  have h1 : tryN.name = "N" := rfl
  have h8 : units tryM = [.inr { name := "", module := "N", substs := [] },
      .inl ("Goal", [], .op "Try" [.op "=" [.op "'" [.name "q"], .int 2]])] := rfl
  have h9 : tryM.extends_ = [] := rfl
  have h10 : tryM.locals = [] := rfl
  have h12 : declared [tryN] 1 tryN = ["q"] := rfl
  have h13 : ["Try"].eraseDups = ["Try"] := rfl
  have h14 : declaredArity [tryN] 1 tryN "q" = 0 := rfl
  rw [definedSeq]
  simp [extWith, h1, h8, h9, h10, h12, h13, h14, twin_tryN, seq_tryN', withParams, tryOp, tryScope]

theorem unitsFlat_try : UnitsFlat [tryN] 2 tryM := by
  have self : ∀ {m : Module}, laterUses? m.defs = true → ∀ q, .inl q ∈ units m → q.2.1 = [] →
      ¬ Mentions q.1 q.2.2 := by
    intro m hd q hq
    obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 (units_inl hq)
    exact (laterUses?_sound hd pre q post e).2
  have fN : UnitsFlat [tryN] 1 tryN' :=
    ⟨unitsLater?_sound (by decide +kernel), self (by decide +kernel), fun x hx => (by cases hx),
      fun i hi => (by cases units_inr hi)⟩
  refine ⟨unitsLater?_sound (by decide +kernel), self (by decide +kernel), fun x hx => (by cases hx),
    fun i hi N hN => ?_⟩
  have : i = { name := "", module := "N", substs := [] } := by simpa [tryM] using units_inr hi
  subst this
  cases (show some tryN = some N from hN)
  rw [twin_tryN]
  exact fN

/-- `y' = k` in a scope that binds none of the three names. -/
theorem holds_prime_eq_int (ρ : Scope U) {y : _root_.String} {k : _root_.Int} (he : ρ.lookup "=" = none)
    (hp : ρ.lookup "'" = none) (hy : ρ.lookup y = none) (m : Moment U) (hm : m.primed = false) :
    M.holds (M.den ρ (.op "=" [.op "'" [.name y], .int k]) m) ↔
      M.free y { cur := m.nxt, nxt := m.nxt, primed := true } = M.ofInt k := by
  rw [den, he]
  change M.holds (M.eq (M.den ρ (.op "'" [.name y]) m) (M.den ρ (.int k) m)) ↔ _
  have h1 : M.den ρ (.op "'" [.name y]) m = M.free y { cur := m.nxt, nxt := m.nxt, primed := true } := by
    rw [den, hp]
    change M.prime (M.den ρ (.name y)) m = _
    rw [prime, hm, den, hy]
    rfl
  have h2 : M.den ρ (.int k) m = M.ofInt k := by rw [den]
  rw [holds_eq, h1, h2]

set_option maxHeartbeats 2000000 in
theorem modSem_try (m : Moment U) : M.holds (M.modSem [tryN] 2 tryM [] (.name "Goal") m) := by
  have f : UnitsFlat [tryN] 2 tryM := unitsFlat_try
  have hx : ¬ Mentions "Try" tryBody := fun h => by
    have : mentions? "Try" tryBody = false := by with_unfolding_all rfl
    rw [mentions?_complete h] at this
    cases this
  have p (o) (h : o ∈ ["Goal", "Try", "=", "'", "/\\", "q", "q^2.N", "A", "ENABLED"]) :
      M.preludeScope.lookup o = none := M.preludeScope_none (by
    revert o
    decide +kernel)
  unfold modSem
  rw [M.defined_seq f, List.nil_append, seq_tryM]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [den, List.lookup_cons_self]
  simp only [tryOp]
  rw [M.opOf_plain (.inl hx)]
  have l : ∀ a, (M.bindParams ["A"] [a] ++ M.tryScope).lookup "ENABLED" = none := fun a => by
    cases a <;> simp [bindParams, tryScope, List.lookup, p "ENABLED" (by simp)]
  have t : ∀ T : Meaning U, List.lookup "Try" (("Try", T) :: M.preludeScope) = some T := fun T => by
    simp [List.lookup]
  rw [den, t]
  show M.holds (M.den (M.bindParams ["A"] [_] ++ M.tryScope) tryBody m)
  rw [tryBody, den, l]
  simp only [prim, denList]
  refine M.holds_ofProp.2 ⟨fun x => if x = "q^2.N" then M.ofInt 1 else M.ofInt 2, ?_⟩
  generalize hA : M.den _ (.op "=" [.op "'" [.name "q"], .int 2]) = A
  have l (o) (h : o ∈ ["=", "'", "/\\", "q^2.N"]) : (M.bindParams ["A"] [.exp A] ++ M.tryScope).lookup o = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact p "=" (by simp)
    · exact p "'" (by simp)
    · exact p "/\\" (by simp)
    · exact p "q^2.N" (by simp)
  have la : (M.bindParams ["A"] [.exp A] ++ M.tryScope).lookup "A" = some (.exp A) := rfl
  rw [den, l "/\\" (by simp)]
  change M.holds (M.conj (M.den _ _ _) (M.den _ _ _))
  rw [holds_conj]
  refine ⟨?_, ?_⟩
  · exact (M.holds_prime_eq_int _ (l "=" (by simp)) (l "'" (by simp)) (l "q^2.N" (by simp)) _ rfl).2 (by simp [free])
  · rw [den, la]
    subst hA
    have ls (T : Meaning U) (o) (h : o ∈ ["=", "'", "q"]) : (("Try", T) :: M.preludeScope).lookup o = none := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact p "=" (by simp)
      · exact p "'" (by simp)
      · exact p "q" (by simp)
    exact (M.holds_prime_eq_int _ (ls _ "=" (by simp)) (ls _ "'" (by simp)) (ls _ "q" (by simp)) _ rfl).2 (by simp [free])

end Manyanlib.Ref.Spec.Model
