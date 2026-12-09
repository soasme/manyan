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

theorem den_len {δ : DEnv} {x κ} {g : Den (.fcn κ)} {n : Nat} (hs : δ.val x = ⟨.fcn κ, g⟩) (hg : g.IsSeq n) :
    den δ (.op "Len" [.name x]) = ⟨.atom, .int n⟩ := by
  rw [(den_seq1 δ _).1]; simp [den, hs, D.op1, Den.lenN_eq hg]

theorem den_app_name {δ : DEnv} {x κ} {g : Den (.fcn κ)} (hs : δ.val x = ⟨.fcn κ, g⟩) (a : Expr) :
    den δ (.op "app" [.name x, a]) = ⟨κ, g.2 ((den δ a).get .atom)⟩ := by
  simp [den, hs]

theorem den_if (δ : DEnv) (p a b : Expr) :
    den δ (.op "IF" [p, a, b]) = @ite _ (den δ p).holds (Classical.propDecidable _) (den δ a) (den δ b) := by
  rw [den] <;> first | exact fun h => absurd h (by decide) | rfl

/-- Sequences.tla: `s \o t == [i \in 1..(Len(s) + Len(t)) |-> IF i \leq Len(s) THEN s[i] ELSE t[i-Len(s)]]`. -/
def concatDef (s t : Expr) : Expr :=
  .bind .fcn "i" (.op ".." [.int 1, .op "+" [.op "Len" [s], .op "Len" [t]]])
    (.op "IF" [.op "<=" [.name "i", .op "Len" [s]], .op "app" [s, .name "i"],
      .op "app" [t, .op "-" [.name "i", .op "Len" [s]]]])

#guard reads "[i \\in 1..(Len(s) + Len(t)) |-> IF i \\leq Len(s) THEN s[i] ELSE t[i-Len(s)]]"
  (concatDef (.name "s") (.name "t"))

/-- `s \o t` is its definition, of sequences `s` and `t`: the same domain,
and the same value at each element of it. -/
theorem concat_def {δ : DEnv} {κ} {g h : Den (.fcn κ)} {m k : Nat}
    (hs : δ.val "s" = ⟨.fcn κ, g⟩) (ht : δ.val "t" = ⟨.fcn κ, h⟩) (hg : g.IsSeq m) (hh : h.IsSeq k)
    (hk : δ.kind (concatDef (.name "s") (.name "t")) = .fcn κ) :
    Den.eqv (.fcn κ) ((den δ (concatDef (.name "s") (.name "t"))).get (.fcn κ))
      ((den δ (.op "\\o" [.name "s", .name "t"])).get (.fcn κ)) := by
  rw [(den_seq2 δ _ _).2]
  simp only [den, hs, ht, D.op2, D.get_mk]
  unfold concatDef at hk ⊢
  rw [den_fcn hk, D.get_mk]
  have hδ : ∀ v : Val, (δ.bind "i" ⟨.atom, v⟩).val "s" = ⟨.fcn κ, g⟩ ∧ (δ.bind "i" ⟨.atom, v⟩).val "t" = ⟨.fcn κ, h⟩ :=
    fun v => ⟨by simp [DEnv.bind, hs], by simp [DEnv.bind, ht]⟩
  have hsum : den δ (.op "+" [.op "Len" [.name "s"], .op "Len" [.name "t"]]) = ⟨.atom, .int ((m + k : Nat) : Int)⟩ := by
    rw [den_int (by simp [D.intOps]) (den_len hs hg) (den_len ht hh)]; simp [D.arith]
  rw [den_int (by simp [D.intOps]) (show den δ (.int 1) = ⟨.atom, .int 1⟩ from rfl) hsum]
  simp only [Den.eqv, D.arith, D.get_mk, Den.concat, Den.lenN_eq hg, Den.lenN_eq hh]
  refine ⟨fun v => range_keys _ v |>.trans (by simp), fun v hv => ?_⟩
  obtain ⟨j, rfl, h1, h2⟩ := hv
  have hi : den (δ.bind "i" ⟨.atom, .int j⟩) (.name "i") = ⟨.atom, .int j⟩ := by simp [den, DEnv.bind]
  rw [den_if, den_app_name (hδ _).1, den_app_name (hδ _).2,
    den_int (by simp [D.intOps]) hi (den_len (hδ _).1 hg),
    den_int (by simp [D.intOps]) hi (den_len (hδ _).1 hg), hi]
  have hj : (Val.int j ∈ keys m) ↔ j ≤ m := by rw [← range_keys]; simp; omega
  by_cases hjm : j ≤ m
  · simp only [D.arith, D.holds, D.get_mk, hjm, Den.lenN_eq hg, hj.2 hjm, ite_true]
    exact Den.eqv_refl _ _
  · simp only [D.arith, D.holds, D.get_mk, hjm, Den.lenN_eq hg, mt hj.1 hjm, ite_false, Val.shift,
      ← Int.sub_eq_add_neg]
    exact Den.eqv_refl _ _

/-- Sequences.tla: `Append(s, e) == s \o <<e>>`. -/
def appendDef (s e : Expr) : Expr := .op "\\o" [s, .op "<<>>" [e]]

#guard reads "s \\o <<e>>" (appendDef (.name "s") (.name "e"))

/-- `Append(s, e)` is `s \o <<e>>`, of a sequence `s`: the same domain, and
the same value at each element of it. -/
theorem append_def {δ : DEnv} {κ} {g : Den (.fcn κ)} {y : Den κ} {m : Nat}
    (hs : δ.val "s" = ⟨.fcn κ, g⟩) (he : δ.val "e" = ⟨κ, y⟩) (hg : g.IsSeq m)
    (hk : δ.kind (.op "<<>>" [.name "e"]) = .fcn κ) :
    Den.eqv (.fcn κ) ((den δ (appendDef (.name "s") (.name "e"))).get (.fcn κ))
      ((den δ (.op "Append" [.name "s", .name "e"])).get (.fcn κ)) := by
  have hT : (den δ (.op "<<>>" [.name "e"])).get (.fcn κ) =
      ((fun v => v ∈ [Val.int 1], D.tableG κ [(.int 1, ⟨κ, y⟩)]) : (Val → Prop) × (Val → Den κ)) := by
    rw [den_tuple hk]; simp [D.table, dens, keys, den, he]
  have h1 : Den.IsSeq (κ := κ) ((fun v => v ∈ [Val.int 1], D.tableG κ [(.int 1, ⟨κ, y⟩)]) :
      (Val → Prop) × (Val → Den κ)) 1 := by
    intro v; simp [keys]
  have ht : D.tableG κ [(Val.int 1, (⟨κ, y⟩ : D))] (.int 1) = y := D.tableG_eq (by simp) (by simp)
  rw [appendDef, (den_seq2 δ _ _).2, (den_seq2 δ _ _).1]
  rw [show den δ (.name "s") = ⟨.fcn κ, g⟩ from hs, show den δ (.name "e") = ⟨κ, y⟩ from he]
  simp only [D.op2, D.get_mk, hT]
  simp only [Den.eqv, Den.concat, Den.append, Den.lenN_eq hg, Den.lenN_eq h1]
  refine ⟨fun _ => trivial, fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_keys.1 hv
  rw [Den.lenN_eq hg]
  by_cases him : i < m
  · have hin : Val.int ((i + 1 : Nat) : Int) ∈ keys m := mem_keys.2 ⟨i, him, rfl⟩
    have hne : Val.int ((i + 1 : Nat) : Int) ≠ .int ((m + 1 : Nat) : Int) := by simp; omega
    simp only [hin, hne, ite_true, ite_false]
    exact Den.eqv_refl _ _
  · have him' : i = m := by omega
    subst him'
    have hout : Val.int ((i + 1 : Nat) : Int) ∉ keys i := fun h => by
      obtain ⟨j, hj, e⟩ := mem_keys.1 h; simp at e; omega
    simp only [hout, ite_false, ite_true, Val.shift]
    rw [show ((i + 1 : Nat) : Int) + -(i : Int) = 1 by omega, ht]
    exact Den.eqv_refl _ _

/-- Sequences.tla: `Tail(s) == CASE s # << >> -> [i \in 1..(Len(s)-1) |-> s[i+1]]`. -/
def tailDef (s : Expr) : Expr :=
  .case [(.op "#" [s, .op "<<>>" []],
    .bind .fcn "i" (.op ".." [.int 1, .op "-" [.op "Len" [s], .int 1]]) (.op "app" [s, .op "+" [.name "i", .int 1]]))] none

#guard reads "CASE s # << >> -> [i \\in 1..(Len(s)-1) |-> s[i+1]]" (tailDef (.name "s"))

/-- `Tail(s)` is its definition, of a sequence `s` not empty: the same
domain, and the same value at each element of it. (Of `<< >>`, the `CASE`
has no arm to take, and TLA⁺ leaves `Tail(<< >>)` unspecified.) -/
theorem tail_def {δ : DEnv} {κ} {g : Den (.fcn κ)} {m : Nat}
    (hs : δ.val "s" = ⟨.fcn κ, g⟩) (hg : g.IsSeq (m + 1))
    (hk0 : δ.kind (.op "<<>>" []) = .fcn κ)
    (hk : δ.kind (.bind .fcn "i" (.op ".." [.int 1, .op "-" [.op "Len" [.name "s"], .int 1]])
      (.op "app" [.name "s", .op "+" [.name "i", .int 1]])) = .fcn κ) :
    Den.eqv (.fcn κ) ((den δ (tailDef (.name "s"))).get (.fcn κ))
      ((den δ (.op "Tail" [.name "s"])).get (.fcn κ)) := by
  have hsd : den δ (.name "s") = ⟨.fcn κ, g⟩ := hs
  have hne : (den δ (.op "#" [.name "s", .op "<<>>" []])).holds := by
    rw [den] <;> try exact fun h => absurd h (by decide)
    rw [hsd, den_tuple hk0]
    simp only [D.table, dens, keys, List.length_nil, List.range_zero, List.map_nil,
      List.zip_nil_left, D.get_mk, D.holds, Den.eqv]
    intro h
    have := ((h.1 (.int 1)).1 ((hg _).2 (mem_keys.2 ⟨0, by omega, rfl⟩)))
    simp at this
  rw [(den_seq1 δ _).2.2, hsd, tailDef, den]
  simp only [denArms, hne, ite_true, D.op1, D.get_mk]
  rw [den_fcn hk, D.get_mk]
  have hl : den δ (.op "-" [.op "Len" [.name "s"], .int 1]) = ⟨.atom, .int (m : Nat)⟩ := by
    rw [den_int (by simp [D.intOps]) (den_len hs hg) rfl]; simp [D.arith]
  rw [den_int (by simp [D.intOps]) (show den δ (.int 1) = ⟨.atom, .int 1⟩ from rfl) hl]
  simp only [Den.eqv, D.arith, D.get_mk, Den.tail, Den.lenN_eq hg, Nat.add_sub_cancel]
  refine ⟨fun v => range_keys _ v, fun v hv => ?_⟩
  obtain ⟨j, rfl, -, -⟩ := hv
  have hsi : (δ.bind "i" ⟨.atom, .int j⟩).val "s" = ⟨.fcn κ, g⟩ := by simp [DEnv.bind, hs]
  have hi : den (δ.bind "i" ⟨.atom, .int j⟩) (.name "i") = ⟨.atom, .int j⟩ := by simp [den, DEnv.bind]
  rw [den_app_name hsi, den_int (by simp [D.intOps]) hi rfl]
  simp only [D.arith, D.get_mk, Val.shift]
  exact Den.eqv_refl _ _

/-- Sequences.tla: `Seq(S) == UNION {[1..n -> S] : n \in Nat}`. -/
def seqDef (S : Expr) : Expr :=
  .op "UNION" [.bind .map "n" (.name "Nat") (.op "->" [.op ".." [.int 1, .name "n"], S])]

#guard reads "UNION {[1..n -> S] : n \\in Nat}" (seqDef (.name "S"))

/-- `Seq(S)` is its definition, of a set `S`: the same members. -/
theorem seq_def {δ : DEnv} (hδ : δ.Std) {κ} {S : Den (.set κ)} (hs : δ.val "S" = ⟨.set κ, S⟩)
    (hk : δ.kind (.bind .map "n" (.name "Nat") (.op "->" [.op ".." [.int 1, .name "n"], .name "S"])) =
      .set (.set (.fcn κ))) :
    Den.eqv (.set (.fcn κ)) ((den δ (seqDef (.name "S"))).get (.set (.fcn κ)))
      ((den δ (.op "Seq" [.name "S"])).get (.set (.fcn κ))) := by
  have hn : den δ (.name "Nat") = ⟨.set .atom, fun v => ∃ i : Nat, v = .int i⟩ := hδ.nat
  have hb : ∀ i : Nat, den (δ.bind "n" ⟨.atom, .int i⟩) (.op "->" [.op ".." [.int 1, .name "n"], .name "S"]) =
      ⟨.set (.fcn κ), Den.recs (keys i) fun _ => S⟩ := by
    intro i
    have hr : den (δ.bind "n" ⟨.atom, .int i⟩) (.op ".." [.int 1, .name "n"]) = D.arith ".." 1 i := by
      rw [den_range]; simp [den, DEnv.bind]
    have hS : (δ.bind "n" ⟨.atom, .int i⟩).val "S" = ⟨.set κ, S⟩ := by simp [DEnv.bind, hs]
    simp only [den, hr, hS, D.arith]
    congr 1
    funext f
    simp only [Den.funs, Den.recs, range_keys]
  have hU : den δ (seqDef (.name "S")) = ⟨.set (.fcn κ), fun f => ∃ T, Den.mem (.set (.fcn κ))
      (fun z => ∃ y, (∃ i : Nat, y = .int i) ∧ den (δ.bind "n" ⟨.atom, y⟩)
        (.op "->" [.op ".." [.int 1, .name "n"], .name "S"]) = ⟨.set (.fcn κ), z⟩) T ∧
      Den.mem (.fcn κ) T f⟩ := by
    unfold seqDef; rw [den, den_map hn hk]; rfl
  have hQ : den δ (.op "Seq" [.name "S"]) = ⟨.set (.fcn κ), fun f => ∃ n, Den.recs (keys n) (fun _ => S) f⟩ := by
    rw [den]; simp only [den, hs]
  rw [hU, hQ, D.get_mk, D.get_mk, Den.eqv_set]
  intro d
  simp only [Den.mem_iff]
  constructor
  · rintro ⟨d', ⟨T, ⟨T', ⟨y, ⟨i, rfl⟩, hy⟩, hT⟩, ⟨f, hf, hdf⟩⟩, hd⟩
    rw [hb] at hy
    simp only [D.mk.injEq, heq_eq_eq, true_and] at hy
    subst hy
    obtain ⟨x, hx, hfx⟩ := (hT f).1 ⟨f, hf, Den.eqv_refl _ _⟩
    exact ⟨x, ⟨i, hx⟩, Den.eqv_trans hd (Den.eqv_trans hdf hfx)⟩
  · rintro ⟨d', ⟨i, hi⟩, hd⟩
    exact ⟨d', ⟨_, ⟨_, ⟨.int i, ⟨i, rfl⟩, hb i⟩, Den.eqv_refl _ _⟩, ⟨d', hi, Den.eqv_refl _ _⟩⟩, hd⟩

end Ref
