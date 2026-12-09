import Ref.Fragment
import Ref.Parse

/-!
# The standard modules' operators, as the modules define them

`den` gives each built-in operator a meaning of its own (`D.op1`,
`D.op2`, `D.arith`). Lamport's standard modules define the same
operators in TLA⁺. This proves the two agree: each operator's
denotation is the denotation of its definition, as the module in the
TLC distribution writes it, under any environment that gives `Nat` the
natural numbers and whose `CHOOSE` chooses.
-/
namespace Ref

/-- What a denotation environment needs of TLA⁺: `Nat` the naturals, and
a choice function that chooses where there is anything to choose. -/
structure DEnv.Std (δ : DEnv) : Prop where
  nat : δ.val "Nat" = ⟨.set .atom, fun v => ∃ i : Nat, v = .int i⟩
  choose : ∀ P : Val → Prop, (∃ v, P v) → P (δ.choose P)

/-! ## Sequences -/

/-- Sequences.tla: `Len(s) == CHOOSE n \in Nat : DOMAIN s = 1..n`. -/
def lenDef (s : Expr) : Expr :=
  .bind .choose "n" (.name "Nat") (.op "=" [.op "DOMAIN" [s], .op ".." [.int 1, .name "n"]])

/-- `e` is what ref's parser reads of `text`. -/
def reads (text : String) (e : Expr) : Bool := match parse text with
  | .ok e' => e'.same e
  | .error _ => false

#guard reads "CHOOSE n \\in Nat : DOMAIN s = 1..n" (lenDef (.name "s"))

theorem den_range (δ : DEnv) (a b : Expr) :
    den δ (.op ".." [a, b]) = match (den δ a).get .atom, (den δ b).get .atom with
      | .int m, .int n => D.arith ".." m n
      | _, _ => ⟨.bool, False⟩ := by
  rw [den] <;> first | exact fun h => absurd h (by decide) | (simp [D.intOps]; done) | (simp [D.intOps]; rfl)

/-- `1..i` of a natural `i` is the keys of a sequence of `i` elements. -/
theorem range_keys (i : Nat) (v : Val) : (∃ j : Int, v = .int j ∧ 1 ≤ j ∧ j ≤ i) ↔ v ∈ keys i := by
  rw [mem_keys]
  constructor
  · rintro ⟨j, rfl, h1, h2⟩
    exact ⟨(j - 1).toNat, by omega, by congr 1; omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(k + 1 : Nat), rfl, by omega, by omega⟩

/-- `Len(s)` is `CHOOSE n \in Nat : DOMAIN s = 1..n`, of a sequence `s`
the name `s` denotes. -/
theorem len_def {δ : DEnv} (hδ : δ.Std) {κ} {g : Den (.fcn κ)} {n : Nat} (hs : δ.val "s" = ⟨.fcn κ, g⟩)
    (hg : g.IsSeq n) : den δ (lenDef (.name "s")) = den δ (.op "Len" [.name "s"]) := by
  rw [(den_seq1 δ _).1]
  simp only [den, hs, D.op1, Den.lenN_eq hg]
  unfold lenDef
  rw [den]
  simp only [den, hδ.nat]
  have hd : ∀ y : Den .atom, den (δ.bind "n" ⟨.atom, y⟩) (.op "DOMAIN" [.name "s"]) = ⟨.set .atom, g.1⟩ := by
    intro y; rw [den]; simp [den, DEnv.bind, hs]
  have hr : ∀ i : Int, den (δ.bind "n" ⟨.atom, .int i⟩) (.op ".." [.int 1, .name "n"]) = D.arith ".." 1 i := by
    intro i; rw [den_range]; simp [den, DEnv.bind]
  suffices h : ∀ P : Val → Prop, (∀ v, P v ↔ v = .int n) →
      (⟨.atom, Den.ofVal .atom (δ.choose P)⟩ : D) = ⟨.atom, .int n⟩ by
    apply h
    intro v
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, h, rfl⟩
      rw [hd, hr] at h
      simp only [D.holds, D.arith, D.get_mk, Den.eqv] at h
      have hk : ∀ v, v ∈ keys n ↔ v ∈ keys i := fun v => by
        rw [← hg v, ← range_keys]
        simpa using h v
      rw [keys_inj hk]
    · rintro rfl
      refine ⟨.int n, ⟨n, rfl⟩, ?_, rfl⟩
      rw [hd, hr]
      simp only [D.holds, D.arith, D.get_mk, Den.eqv]
      intro d
      simp only [exists_eq_right', hg d, range_keys]
  intro P hP
  rw [(hP _).1 (hδ.choose P ⟨_, (hP _).2 rfl⟩)]
  rfl

/-- Sequences.tla: `Head(s) == s[1]`. -/
def headDef (s : Expr) : Expr := .op "app" [s, .int 1]

#guard reads "s[1]" (headDef (.name "s"))

/-- `Head(s)` is `s[1]`, of a function `s` the name `s` denotes. -/
theorem head_def {δ : DEnv} {κ} {g : Den (.fcn κ)} (hs : δ.val "s" = ⟨.fcn κ, g⟩) :
    den δ (headDef (.name "s")) = den δ (.op "Head" [.name "s"]) := by
  rw [(den_seq1 δ _).2.1, headDef]
  simp [den, hs, D.op1]

end Ref
