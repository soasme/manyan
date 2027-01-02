import Manyanlib.Ref.Modules
import Manyanlib.Ref.Spec.Den
import Manyanlib.Ref.Spec.Card
import Manyanlib.Ref.Spec.Lazy
import Manyanlib.Ref.Spec.TlaArith

/-!
# The standard modules' operators, in every model

Sequences.tla, Integers.tla and FiniteSets.tla define `Len`, `Seq`, `\o`, `..`, `\div`, `%`,
`\geq`, `<`, `>`, `-.` and the rest in TLA⁺ (`Manyanlib/Ref/Modules.lean` writes the definitions out). `Spec.Model.den`
reads each built-in as an operator of TLAPS's logic (`Len`, `Seq`, `..`, `\div`, `%`, `<`, `-.`) or, where TLAPS has none,
as the module's own definition (`preludeSrc`). Here the two agree, in every model of TLAPS's axioms and under every scope
that leaves the operators' names unbound: the meaning of a built-in is the meaning of its definition.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U}

/-- The operators a scope binds none of: a name bound by the scope would replace the built-in. -/
def builtinNames : List _root_.String :=
  ["Nat", "Len", "DOMAIN", "..", "=", "#", "<=", "<", ">", ">=", "+", "-", "*", "\\div", "%", "-.", "app", "IF",
   "UNION", "->", "/\\", "<<>>", "Head", "Tail", "Append", "\\o", "Seq", "Cardinality", "IsFiniteSet"]

def NoOps (ρ : Scope U) : Prop := ∀ x ∈ builtinNames, ρ.lookup x = none

/-- Sequences.tla: `Len(s) == CHOOSE n \in Nat : DOMAIN s = 1..n`. -/
theorem len_def {κ : Scope U} (hκ : NoOps κ) (s : Exp U) :
    M.den (("s", .exp s) :: κ) (lenDef (.name "s")) = M.den (("s", .exp s) :: κ) (.op "Len" [.name "s"]) := by
  have h1 : κ.lookup "Nat" = none := hκ _ (by decide)
  have h2 : κ.lookup "Len" = none := hκ _ (by decide)
  have h3 : κ.lookup "DOMAIN" = none := hκ _ (by decide)
  have h4 : κ.lookup ".." = none := hκ _ (by decide)
  have h5 : κ.lookup "=" = none := hκ _ (by decide)
  funext m
  simp [lenDef, Model.den, Model.denList, List.lookup, h1, h2, h3, h4, h5]
  with_unfolding_all rfl

/-- Sequences.tla: `Seq(S) == UNION {[1..n -> S] : n \in Nat}`. -/
theorem seq_def {κ : Scope U} (hκ : NoOps κ) (S : Exp U) :
    M.den (("S", .exp S) :: κ) (seqDef (.name "S")) = M.den (("S", .exp S) :: κ) (.op "Seq" [.name "S"]) := by
  have h1 : κ.lookup "Nat" = none := hκ _ (by decide)
  have h2 : κ.lookup "UNION" = none := hκ _ (by decide)
  have h3 : κ.lookup "->" = none := hκ _ (by decide)
  have h4 : κ.lookup ".." = none := hκ _ (by decide)
  have h5 : κ.lookup "Seq" = none := hκ _ (by decide)
  funext m
  simp [seqDef, Model.den, Model.denList, List.lookup, h1, h2, h3, h4, h5]
  with_unfolding_all rfl

/-- Integers.tla (by Reals.tla's `Int`): `a..b == {i \in Int : a <= i /\ i <= b}`. -/
theorem range_def {κ : Scope U} (hκ : NoOps κ) (a b : Exp U) :
    M.den (("a", .exp a) :: ("b", .exp b) :: ("R!Int", .exp fun _ => M.Int) :: κ) (rangeDef (.name "a") (.name "b")) =
      M.den (("a", .exp a) :: ("b", .exp b) :: ("R!Int", .exp fun _ => M.Int) :: κ) (.op ".." [.name "a", .name "b"]) := by
  have h1 : κ.lookup "<=" = none := hκ _ (by decide)
  have h2 : κ.lookup "/\\" = none := hκ _ (by decide)
  have h3 : κ.lookup ".." = none := hκ _ (by decide)
  funext m
  simp [rangeDef, Model.den, Model.denList, List.lookup, h1, h2, h3]
  with_unfolding_all rfl


/-- Integers.tla: `a \div b == CHOOSE n \in Int : \E r \in 0 .. (b-1) : a = b * n + r`, of integers `a` and `b`: the
axiom of IntegerDivision.thy. -/
theorem div_def (h : M.Axioms) {κ : Scope U} (hκ : NoOps κ) (a b : Exp U) (m : Moment U)
    (ha : M.holds (M.mem (a m) M.Int)) (hb : M.holds (M.mem (b m) M.Int)) :
    M.den (("a", .exp a) :: ("b", .exp b) :: ("R!Int", .exp fun _ => M.Int) :: κ) (divDef (.name "a") (.name "b")) m =
      M.den (("a", .exp a) :: ("b", .exp b) :: ("R!Int", .exp fun _ => M.Int) :: κ) (.op "\\div" [.name "a", .name "b"]) m := by
  have h1 : κ.lookup "+" = none := hκ _ (by decide)
  have h2 : κ.lookup "*" = none := hκ _ (by decide)
  have h3 : κ.lookup "-" = none := hκ _ (by decide)
  have h4 : κ.lookup ".." = none := hκ _ (by decide)
  have h5 : κ.lookup "=" = none := hκ _ (by decide)
  have h6 : κ.lookup "\\div" = none := hκ _ (by decide)
  simp [divDef, Model.den, Model.denList, List.lookup, h1, h2, h3, h4, h5, h6]
  show M.bChoose _ _ = M.div (a m) (b m)
  rw [h.int_div_def _ _ ha hb]
  rfl

/-- Integers.tla: `a % b == a - b * (a \\div b)`. -/
theorem mod_def {κ : Scope U} (hκ : NoOps κ) (a b : Exp U) :
    M.den (("a", .exp a) :: ("b", .exp b) :: κ) (modDef (.name "a") (.name "b")) =
      M.den (("a", .exp a) :: ("b", .exp b) :: κ) (.op "%" [.name "a", .name "b"]) := by
  have h1 : κ.lookup "-" = none := hκ _ (by decide)
  have h2 : κ.lookup "*" = none := hκ _ (by decide)
  have h3 : κ.lookup "\\div" = none := hκ _ (by decide)
  have h4 : κ.lookup "%" = none := hκ _ (by decide)
  funext m
  simp [modDef, Model.den, Model.denList, List.lookup, h1, h2, h3, h4]
  with_unfolding_all rfl

/-- Integers.tla: `a \\geq b == b <= a`, `a < b == a <= b /\\ a # b` and `a > b == b < a`. -/
theorem order_defs {κ : Scope U} (hκ : NoOps κ) (a b : Exp U) :
    M.den (("a", .exp a) :: ("b", .exp b) :: κ) (geqDef (.name "a") (.name "b")) =
      M.den (("a", .exp a) :: ("b", .exp b) :: κ) (.op ">=" [.name "a", .name "b"]) ∧
    M.den (("a", .exp a) :: ("b", .exp b) :: κ) (ltDef (.name "a") (.name "b")) =
      M.den (("a", .exp a) :: ("b", .exp b) :: κ) (.op "<" [.name "a", .name "b"]) ∧
    M.den (("a", .exp a) :: ("b", .exp b) :: κ) (gtDef (.name "a") (.name "b")) =
      M.den (("a", .exp a) :: ("b", .exp b) :: κ) (.op ">" [.name "a", .name "b"]) := by
  have h1 : κ.lookup "<=" = none := hκ _ (by decide)
  have h2 : κ.lookup "#" = none := hκ _ (by decide)
  have h3 : κ.lookup "/\\" = none := hκ _ (by decide)
  have h4 : κ.lookup "<" = none := hκ _ (by decide)
  have h5 : κ.lookup ">" = none := hκ _ (by decide)
  have h6 : κ.lookup ">=" = none := hκ _ (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> funext m <;>
    simp [geqDef, ltDef, gtDef, Model.den, Model.denList, List.lookup, h1, h2, h3, h4, h5, h6] <;>
    with_unfolding_all rfl

/-- Integers.tla: `-. a == 0 - a`, of an integer `a`. -/
theorem neg_def (h : M.Axioms) {κ : Scope U} (hκ : NoOps κ) (a : Exp U) (m : Moment U)
    (ha : M.holds (M.mem (a m) M.Int)) :
    M.den (("a", .exp a) :: κ) (negDef (.name "a")) m = M.den (("a", .exp a) :: κ) (.op "-." [.name "a"]) m := by
  have h1 : κ.lookup "-" = none := hκ _ (by decide)
  have h2 : κ.lookup "-." = none := hκ _ (by decide)
  obtain ⟨z, hz⟩ := Int_ofInt h ha
  simp [negDef, Model.den, Model.denList, List.lookup, h1, h2]
  show M.subint (M.ofInt 0) (a m) = M.uminus (a m)
  rw [hz, subint_ofInt h, uminus_ofInt h, Int.zero_sub]

/-- Sequences.tla: `Head(s) == s[1]`. -/
theorem head_def {κ : Scope U} (hκ : NoOps κ) (s : Exp U) :
    M.den (("s", .exp s) :: κ ++ M.preludeScope) (headDef (.name "s")) =
      M.den (("s", .exp s) :: κ ++ M.preludeScope) (.op "Head" [.name "s"]) := by
  have h1 : κ.lookup "Head" = none := hκ _ (by decide)
  have h2 : κ.lookup "app" = none := hκ _ (by decide)
  funext m
  simp [headDef, Model.den, Model.denList, List.lookup, List.lookup_append, h1, h2, Model.preludeScope, prelude,
    Model.denArgs, Model.bindParams]

/-- Sequences.tla: `Tail(s) == CASE s # << >> -> [i \\in 1..(Len(s)-1) |-> s[i+1]]`. -/
theorem tail_def {κ : Scope U} (hκ : NoOps κ) (s : Exp U) :
    M.den (("s", .exp s) :: κ ++ M.preludeScope) (tailDef (.name "s")) =
      M.den (("s", .exp s) :: κ ++ M.preludeScope) (.op "Tail" [.name "s"]) := by
  have hs : ∀ x ∈ builtinNames, κ.lookup x = none := hκ
  funext m
  simp [tailDef, Model.den, Model.denList, List.lookup, List.lookup_append, hs "Tail" (by decide), hs "app" (by decide),
    hs "#" (by decide), hs "<<>>" (by decide), hs "-" (by decide), hs "+" (by decide), hs "Len" (by decide),
    hs ".." (by decide), Model.preludeScope, prelude, Model.denArgs, Model.bindParams, Model.denArms]

/-- Sequences.tla: `Append(s, e) == s \\o <<e>>`. -/
theorem append_def {κ : Scope U} (hκ : NoOps κ) (s e : Exp U) :
    M.den (("s", .exp s) :: ("e", .exp e) :: κ ++ M.preludeScope) (appendDef (.name "s") (.name "e")) =
      M.den (("s", .exp s) :: ("e", .exp e) :: κ ++ M.preludeScope) (.op "Append" [.name "s", .name "e"]) := by
  have hs : ∀ x ∈ builtinNames, κ.lookup x = none := hκ
  funext m
  simp [appendDef, Model.den, Model.denList, List.lookup, List.lookup_append, hs "Append" (by decide),
    hs "\\o" (by decide), hs "<<>>" (by decide), Model.preludeScope, prelude, Model.denArgs, Model.bindParams]

/-- Sequences.tla: `s \\o t == [i \\in 1..(Len(s) + Len(t)) |-> IF i \\leq Len(s) THEN s[i] ELSE t[i-Len(s)]]`. -/
theorem concat_def {κ : Scope U} (hκ : NoOps κ) (s t : Exp U) :
    M.den (("s", .exp s) :: ("t", .exp t) :: κ ++ M.preludeScope) (concatDef (.name "s") (.name "t")) =
      M.den (("s", .exp s) :: ("t", .exp t) :: κ ++ M.preludeScope) (.op "\\o" [.name "s", .name "t"]) := by
  have hs : ∀ x ∈ builtinNames, κ.lookup x = none := hκ
  funext m
  simp [concatDef, Model.den, Model.denList, List.lookup, List.lookup_append, hs "\\o" (by decide),
    hs "app" (by decide), hs "IF" (by decide), hs "<=" (by decide), hs "-" (by decide), hs "+" (by decide),
    hs "Len" (by decide), hs ".." (by decide), Model.preludeScope, prelude, Model.denArgs, Model.bindParams]

open Classical in
/-- FiniteSets.tla: `Cardinality` recurs on `SUBSET S`, `Cardinality(S) = IF S = {} THEN 0 ELSE 1 + Cardinality(S \\ {CHOOSE x : x \\in S})`,
of a set of `n` distinct elements. -/
theorem card_recurs (h : M.Axioms) {xs : List U} (hn : xs.Nodup) :
    cardOf M (M.enum xs) = M.cond (M.eq (M.enum xs) (M.enum [])) (M.ofInt 0)
      (M.addint (M.ofInt 1) (cardOf M (M.setminus (M.enum xs) (M.enum [M.Choice fun x => M.mem x (M.enum xs)])))) := by
  by_cases he : xs = []
  · subst he
    rw [cond_pos (holds_eq.2 rfl)]
    exact card_enum h List.nodup_nil
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs he
    have hc := M.chooseI (fun x => M.mem x (M.enum xs)) x ((holds_mem_enum h).2 hx)
    have hc' : M.Choice (fun x => M.mem x (M.enum xs)) ∈ xs := (holds_mem_enum h).1 hc
    have hne : M.enum xs ≠ M.enum [] := fun e => not_mem_empty h x (by
      have := (holds_mem_enum h (l := xs)).2 hx; rwa [e] at this)
    rw [cond_neg (fun e => hne (holds_eq.1 e))]
    have hset : M.setminus (M.enum xs) (M.enum [M.Choice fun x => M.mem x (M.enum xs)]) =
        M.enum (xs.erase (M.Choice fun x => M.mem x (M.enum xs))) := by
      refine ext h fun y => ?_
      unfold setminus notin
      rw [holds_mem_subsetOf h, holds_not, holds_mem_enum h, holds_mem_enum h, holds_mem_enum h,
        List.mem_singleton, hn.mem_erase_iff]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    rw [hset, card_enum h hn, card_enum h (hn.erase _), addint_ofInt h, List.length_erase_of_mem hc']
    have : 0 < xs.length := List.length_pos_of_mem hc'
    congr 1; omega

/-- FiniteSets.tla: `IsFiniteSet(S) == \\E seq \\in Seq(S) : \\A s \\in S : \\E n \\in 1..Len(seq) : seq[n] = s` holds just
where some list has exactly `S`'s members. -/
theorem isFiniteSet_def (h : M.Axioms) {κ : Scope U} (hκ : NoOps κ) (S : Exp U) (m : Moment U) :
    M.holds (M.den (("S", .exp S) :: κ) (isFiniteSetDef (.name "S")) m) ↔
      ∃ xs : List U, ∀ y, M.holds (M.mem y (S m)) ↔ y ∈ xs := by
  have h1 : κ.lookup "Seq" = none := hκ _ (by decide)
  have h2 : κ.lookup "Len" = none := hκ _ (by decide)
  have h3 : κ.lookup ".." = none := hκ _ (by decide)
  have h4 : κ.lookup "app" = none := hκ _ (by decide)
  have h5 : κ.lookup "=" = none := hκ _ (by decide)
  have : M.den (("S", .exp S) :: κ) (isFiniteSetDef (.name "S")) m = M.isFiniteOf (S m) := by
    simp [isFiniteSetDef, Model.den, Model.denList, List.lookup, h1, h2, h3, h4, h5]
    with_unfolding_all rfl
  rw [this]
  constructor
  · unfold isFiniteOf
    rw [holds_bEx]
    rintro ⟨sq, hsq, hall⟩
    obtain ⟨n, hf⟩ := (holds_mem_Seq h).1 hsq
    obtain ⟨-, hd, hr⟩ := (holds_mem_FuncSet h).1 hf
    refine ⟨(List.range n).map fun (i : _root_.Nat) => M.fapply sq (M.ofInt ((i : _root_.Int) + 1)), fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · obtain ⟨k, hk, he⟩ := holds_bEx.1 (holds_bAll.1 hall y hy)
      rw [Len_of_DOMAIN h hd, ← one_eq h, holds_mem_seqDom h] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      exact List.mem_map.2 ⟨i, List.mem_range.2 hi, holds_eq.1 he⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hr _ ((holds_mem_seqDom h).2 ⟨i, List.mem_range.1 hi, rfl⟩)
  · rintro ⟨xs, hxs⟩
    have : S m = M.enum xs := ext h fun y => by rw [hxs, holds_mem_enum h]
    rw [this]
    exact isFinite_enum h xs

end Manyanlib.Ref.Spec.Model
