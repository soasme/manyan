import Manyanlib.Ref.Fragment
import Manyanlib.Ref.Parse

/-!
# The standard modules' operators, as the modules define them

`den` gives each built-in operator a meaning of its own (`D.op1`,
`D.op2`, `D.arith`). Lamport's standard modules define the same
operators in TLA⁺. This proves the two agree: each operator's
denotation is the denotation of its definition, as the module in the
TLC distribution writes it, under any environment that gives `Nat` the
natural numbers and whose `CHOOSE` chooses.
-/
namespace Manyanlib.Ref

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

/-! ## Naturals, as *Specifying Systems* defines it

The TLC jar's Naturals is a stub, TLC building arithmetic in. The book's
(`SpecifyingSystems/Standard/Naturals.tla` in tlaplus/Examples, copied
to `tests/ref/SpecifyingSystems`) defines `..`, `\div` and `%` over
ProtoReals' integers, `R!Int`. -/

/-- The integers, as `R!Int` denotes them. -/
def IntsAt (δ : DEnv) : Prop := δ.val "R!Int" = ⟨.set .atom, fun v => ∃ i : Int, v = .int i⟩

theorem den_arith {δ : DEnv} {a b : Expr} {m n : Int} (o : String) (ha : den δ a = ⟨.atom, .int m⟩)
    (hb : den δ b = ⟨.atom, .int n⟩) (ho : o ∈ D.intOps := by simp [D.intOps]) :
    den δ (.op o [a, b]) = D.arith o m n := den_int ho ha hb

theorem den_bound (δ : DEnv) (x : String) (d : D) : den (δ.bind x d) (.name x) = d := by simp [den, DEnv.bind]

theorem den_free {δ : DEnv} {y : String} {e : D} (x : String) {d : D} (h : den δ (.name y) = e)
    (hxy : y ≠ x := by decide) : den (δ.bind x d) (.name y) = e := by simpa [den, DEnv.bind, hxy] using h

/-- Naturals.tla: `a .. b == {i \in R!Int : (a \leq i) /\ (i \leq b)}`. -/
def rangeDef (a b : Expr) : Expr :=
  .bind .filter "i" (.name "R!Int") (.op "/\\" [.op "<=" [a, .name "i"], .op "<=" [.name "i", b]])

#guard reads "{i \\in R!Int : (a \\leq i) /\\ (i \\leq b)}" (rangeDef (.name "a") (.name "b"))

/-- `a .. b` is its definition, of integers `a` and `b`. -/
theorem range_def {δ : DEnv} (hI : IntsAt δ) {m n : Int}
    (ha : δ.val "a" = ⟨.atom, .int m⟩) (hb : δ.val "b" = ⟨.atom, .int n⟩) :
    den δ (rangeDef (.name "a") (.name "b")) = den δ (.op ".." [.name "a", .name "b"]) := by
  have ha0 : den δ (.name "a") = _ := ha
  have hb0 : den δ (.name "b") = _ := hb
  rw [den_arith ".." ha0 hb0]
  have hab : ∀ i : Int, (den (δ.bind "i" ⟨.atom, .int i⟩)
      (.op "/\\" [.op "<=" [.name "a", .name "i"], .op "<=" [.name "i", .name "b"]])).holds ↔ m ≤ i ∧ i ≤ n := by
    intro i
    rw [den]
    simp only [den_arith "<=" (den_free "i" ha0) (den_bound _ _ _), den_arith "<=" (den_bound _ _ _) (den_free "i" hb0),
      D.arith, D.holds, D.get_mk]
  unfold rangeDef
  simp only [den, show δ.val "R!Int" = _ from hI, D.arith, Den.mem]
  congr 1
  funext v
  apply propext
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, rfl, (hab i).1 h⟩
  · rintro ⟨i, rfl, h⟩; exact ⟨⟨i, rfl⟩, (hab i).2 h⟩

/-- Naturals.tla: `a \div b == CHOOSE n \in R!Int : \E r \in 0 .. (b-1) : a =  b * n + r`. -/
def divDef (a b : Expr) : Expr :=
  .bind .choose "n" (.name "R!Int") (.bind .ex "r" (.op ".." [.int 0, .op "-" [b, .int 1]])
    (.op "=" [a, .op "+" [.op "*" [b, .name "n"], .name "r"]]))

#guard reads "CHOOSE n \\in R!Int : \\E r \\in 0 .. (b-1) : a =  b * n + r" (divDef (.name "a") (.name "b"))

/-- `a \div b` is its definition, of integers `a` and `b > 0`. (Of
`b ≤ 0`, nothing satisfies it, and TLA⁺ leaves `a \div b` unspecified.) -/
theorem div_def {δ : DEnv} (hI : IntsAt δ) (hc : ∀ P : Val → Prop, (∃ v, P v) → P (δ.choose P)) {m n : Int}
    (ha : δ.val "a" = ⟨.atom, .int m⟩) (hb : δ.val "b" = ⟨.atom, .int n⟩) (hn : 0 < n) :
    den δ (divDef (.name "a") (.name "b")) = den δ (.op "\\div" [.name "a", .name "b"]) := by
  have ha0 : den δ (.name "a") = _ := ha
  have hb0 : den δ (.name "b") = _ := hb
  rw [den_arith "\\div" ha0 hb0]
  simp only [D.arith, hn, ite_true]
  -- the body holds of `q` and `r` just where `a = b * q + r`
  have heq : ∀ q r : Int, (den (((δ.bind "n" ⟨.atom, .int q⟩).bind "r" ⟨.atom, .int r⟩))
      (.op "=" [.name "a", .op "+" [.op "*" [.name "b", .name "n"], .name "r"]])).holds ↔ m = n * q + r := by
    intro q r
    rw [den, den_free "r" (den_free "n" ha0)]
    simp only [den_arith "+" (den_arith "*" (den_free "r" (den_free "n" hb0)) (den_free "r" (den_bound _ _ _)))
      (den_bound _ _ _), D.arith, D.holds, D.get_mk, Den.eqv, Val.int.injEq]
  have hbody : ∀ q : Int, (den (δ.bind "n" ⟨.atom, .int q⟩) (.bind .ex "r" (.op ".." [.int 0, .op "-" [.name "b", .int 1]])
      (.op "=" [.name "a", .op "+" [.op "*" [.name "b", .name "n"], .name "r"]]))).holds ↔ q = m / n := by
    intro q
    rw [den]
    simp only [den_arith ".." (show den _ (.int 0) = ⟨.atom, .int 0⟩ from rfl)
      (den_arith "-" (den_free "n" hb0) (show den _ (.int 1) = ⟨.atom, .int 1⟩ from rfl)), D.arith, D.holds, D.get_mk,
      Den.mem]
    constructor
    · rintro ⟨_, ⟨r, rfl, h0, h1⟩, h⟩
      exact ((Int.ediv_emod_unique hn).2 ⟨by have := (heq q r).1 h; omega, h0, by omega⟩).1.symm
    · rintro rfl
      exact ⟨.int (m % n), ⟨m % n, rfl, Int.emod_nonneg _ (by omega), by have := Int.emod_lt_of_pos m hn; omega⟩,
        (heq _ _).2 (by rw [Int.emod_def]; omega)⟩
  unfold divDef
  simp only [den, show δ.val "R!Int" = _ from hI]
  suffices h : ∀ P : Val → Prop, (∀ v, P v ↔ v = .int (m / n)) →
      (⟨.atom, Den.ofVal .atom (δ.choose P)⟩ : D) = ⟨.atom, .int (m / n)⟩ by
    apply h
    intro v
    constructor
    · rintro ⟨y, ⟨q, rfl⟩, h, rfl⟩; rw [(hbody q).1 h]
    · rintro rfl; exact ⟨_, ⟨m / n, rfl⟩, (hbody _).2 rfl, rfl⟩
  intro P hP
  rw [(hP _).1 (hc P ⟨_, (hP _).2 rfl⟩)]
  rfl

/-- Naturals.tla: `a % b == a  -  b * (a \div b)`. -/
def modDef (a b : Expr) : Expr := .op "-" [a, .op "*" [b, .op "\\div" [a, b]]]

#guard reads "a  -  b * (a \\div b)" (modDef (.name "a") (.name "b"))

/-- `a % b` is its definition, of integers `a` and `b > 0`. -/
theorem mod_def {δ : DEnv} {m n : Int} (ha : δ.val "a" = ⟨.atom, .int m⟩) (hb : δ.val "b" = ⟨.atom, .int n⟩)
    (hn : 0 < n) : den δ (modDef (.name "a") (.name "b")) = den δ (.op "%" [.name "a", .name "b"]) := by
  have ha0 : den δ (.name "a") = _ := ha
  have hb0 : den δ (.name "b") = _ := hb
  have hd : den δ (.op "\\div" [.name "a", .name "b"]) = ⟨.atom, .int (m / n)⟩ := by
    rw [den_arith "\\div" ha0 hb0]; simp [D.arith, hn]
  rw [modDef, den_arith "-" ha0 (den_arith "*" hb0 hd), den_arith "%" ha0 hb0]
  simp [D.arith, hn, Int.emod_def]

/-- Naturals.tla: `a \geq b == b \leq a`, `a < b == (a \leq b) /\ (a # b)`,
`a > b == b < a`. -/
def geqDef (a b : Expr) : Expr := .op "<=" [b, a]
def ltDef (a b : Expr) : Expr := .op "/\\" [.op "<=" [a, b], .op "#" [a, b]]
def gtDef (a b : Expr) : Expr := .op "<" [b, a]

#guard reads "b \\leq a" (geqDef (.name "a") (.name "b"))
#guard reads "(a \\leq b) /\\ (a # b)" (ltDef (.name "a") (.name "b"))
#guard reads "b < a" (gtDef (.name "a") (.name "b"))

/-- `\geq`, `<` and `>` are their definitions, of integers `a` and `b`. -/
theorem order_defs {δ : DEnv} {m n : Int} (ha : δ.val "a" = ⟨.atom, .int m⟩) (hb : δ.val "b" = ⟨.atom, .int n⟩) :
    den δ (geqDef (.name "a") (.name "b")) = den δ (.op ">=" [.name "a", .name "b"]) ∧
    den δ (ltDef (.name "a") (.name "b")) = den δ (.op "<" [.name "a", .name "b"]) ∧
    den δ (gtDef (.name "a") (.name "b")) = den δ (.op ">" [.name "a", .name "b"]) := by
  have ha0 : den δ (.name "a") = _ := ha
  have hb0 : den δ (.name "b") = _ := hb
  refine ⟨?_, ?_, ?_⟩
  · rw [geqDef, den_arith "<=" hb0 ha0, den_arith ">=" ha0 hb0]; simp [D.arith]
  · rw [ltDef, den, den_arith "<" ha0 hb0]
    simp only [den_arith "<=" ha0 hb0, D.arith, D.holds, D.get_mk]
    rw [den, ha0, hb0]
    simp only [D.get_mk, Den.eqv, Val.int.injEq]
    congr 1
    exact propext ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨by omega, by omega⟩⟩
  · rw [gtDef, den_arith "<" hb0 ha0, den_arith ">" ha0 hb0]; simp [D.arith]

/-- Integers.tla: `-. a == 0 - a`. -/
def negDef (a : Expr) : Expr := .op "-" [.int 0, a]

#guard reads "0 - a" (negDef (.name "a"))

/-- `-. a` is its definition, of an integer `a`. -/
theorem neg_def {δ : DEnv} {m : Int} (ha : δ.val "a" = ⟨.atom, .int m⟩) :
    den δ (negDef (.name "a")) = den δ (.op "-." [.name "a"]) := by
  rw [negDef, den_arith "-" rfl (show den δ (.name "a") = _ from ha)]
  simp [den, ha, D.arith]

/-! ## FiniteSets

`Cardinality(S)` recurs on `SUBSET S`, which `den`'s recursive functions,
on sets of atoms, do not reach; so this proves of `Den.card` what the
definition says of `CS`. -/

/-- A set with `n + 1` members, less one of them, has `n`. -/
theorem Den.Count.erase {κ} {T : Den (.set κ)} {n : Nat} {x : Den κ} (h : Den.Count κ T (n + 1))
    (hx : Den.mem κ T x) : Den.Count κ (fun y => Den.mem κ T y ∧ ¬ Den.eqv κ y x) n := by
  obtain ⟨ys, hl, hm, hc, hp⟩ := h
  -- membership in a set closed under `=` is holding of it
  have hR : ∀ z, Den.mem κ (fun y => Den.mem κ T y ∧ ¬ Den.eqv κ y x) z ↔ Den.mem κ T z ∧ ¬ Den.eqv κ z x :=
    fun z => by
      rw [Den.mem_iff]
      exact ⟨fun ⟨d, ⟨hd, hn⟩, e⟩ => ⟨Den.mem_congr hd (Den.eqv_symm e), fun e' => hn (Den.eqv_trans (Den.eqv_symm e) e')⟩,
        fun h => ⟨z, h, Den.eqv_refl _ _⟩⟩
  obtain ⟨y', hy', hxy⟩ := hc x hx
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy'
  have hp' := List.pairwise_append.1 hp
  have hne : ∀ z ∈ l1 ++ l2, ¬ Den.eqv κ z x := by
    intro z hz e
    have e' := Den.eqv_trans e hxy
    rcases List.mem_append.1 hz with hz | hz
    · exact hp'.2.2 z hz y' (by simp) e'
    · exact (List.pairwise_cons.1 hp'.2.1).1 z hz (Den.eqv_symm e')
  refine ⟨l1 ++ l2, by simp at hl ⊢; omega, fun z hz => (hR z).2 ⟨hm z (by rcases List.mem_append.1 hz with h | h <;> simp [h]), hne z hz⟩,
    fun z hz => ?_, ?_⟩
  · obtain ⟨hzT, hzx⟩ := (hR z).1 hz
    obtain ⟨w, hw, e⟩ := hc z hzT
    rcases List.mem_append.1 hw with hw | hw
    · exact ⟨w, List.mem_append_left _ hw, e⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact absurd (Den.eqv_trans e (Den.eqv_symm hxy)) hzx
      · exact ⟨w, List.mem_append_right _ hw, e⟩
  · exact hp.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)

open Classical in
/-- FiniteSets.tla: `Cardinality(S) == LET CS[T \in SUBSET S] == IF T = {} THEN 0
ELSE 1 + CS[T \ {CHOOSE x : x \in T}] IN CS[S]`. Of a finite `S`, any `CS`
that recurs so, whatever `CHOOSE` chooses, is `Den.card` at `S`. -/
theorem cardinality_def {κ} {S : Den (.set κ)} {n : Nat} (hS : Den.Count κ S n)
    (CS : Den (.set κ) → Nat) (choose : Den (.set κ) → Den κ)
    (hc : ∀ T, (∃ y, Den.mem κ T y) → Den.mem κ T (choose T))
    (hCS : ∀ T : Den (.set κ), (∀ y, Den.mem κ T y → Den.mem κ S y) →
      CS T = if ∀ y, ¬ Den.mem κ T y then 0
        else 1 + CS (fun y => Den.mem κ T y ∧ ¬ Den.eqv κ y (choose T))) :
    CS S = Den.card κ S := by
  rw [Den.card_eq hS]
  suffices h : ∀ n T, Den.Count κ T n → (∀ y, Den.mem κ T y → Den.mem κ S y) → CS T = n from
    h n S hS fun _ => id
  intro n
  induction n with
  | zero =>
    rintro T ⟨ys, hl, -, hcov, -⟩ hT
    have h0 : ∀ y, ¬ Den.mem κ T y := fun y hy => by
      obtain ⟨_, hy', -⟩ := hcov y hy
      simp_all
    rw [hCS T hT]
    simp [h0]
  | succ n ih =>
    intro T hn hT
    have ⟨ys, hl, hm, _, _⟩ := hn
    have hy : ∃ y, Den.mem κ T y := match ys, hl with | y :: _, _ => ⟨y, hm y (by simp)⟩
    have h0 : ¬ ∀ y, ¬ Den.mem κ T y := fun h => h _ hy.choose_spec
    rw [hCS T hT]
    simp only [h0, ↓reduceIte]
    rw [ih _ (hn.erase (hc T hy)), Nat.add_comm]
    intro y hy'
    rw [Den.mem_iff] at hy'
    obtain ⟨d, ⟨hd, -⟩, e⟩ := hy'
    exact hT y (Den.mem_congr hd (Den.eqv_symm e))

open Classical in
/-- A subset of a finite set is finite. -/
theorem Den.Count.sub {κ} {S T : Den (.set κ)} {n : Nat} (h : Den.Count κ S n)
    (hT : ∀ y, Den.mem κ T y → Den.mem κ S y) : ∃ m, Den.Count κ T m := by
  obtain ⟨ys, -, -, hc, hp⟩ := h
  refine ⟨_, ys.filter (Den.mem κ T ·), rfl, fun y hy => by simpa using (List.mem_filter.1 hy).2,
    fun z hz => ?_, hp.filter _⟩
  obtain ⟨y, hy, e⟩ := hc z (hT z hz)
  exact ⟨y, List.mem_filter.2 ⟨hy, by simpa using Den.mem_congr hz e⟩, e⟩

open Classical in
/-- And `Den.card` so recurs: the `CS` of `cardinality_def` is there to be had. -/
theorem card_recurs {κ} {S : Den (.set κ)} {n : Nat} (hS : Den.Count κ S n) (choose : Den (.set κ) → Den κ)
    (hc : ∀ T, (∃ y, Den.mem κ T y) → Den.mem κ T (choose T))
    (T : Den (.set κ)) (hT : ∀ y, Den.mem κ T y → Den.mem κ S y) :
    Den.card κ T = if ∀ y, ¬ Den.mem κ T y then 0
      else 1 + Den.card κ (fun y => Den.mem κ T y ∧ ¬ Den.eqv κ y (choose T)) := by
  obtain ⟨m, hm⟩ := hS.sub hT
  split
  · next h0 =>
    exact Den.card_eq ⟨[], by rfl, by simp, fun y hy => absurd hy (h0 y), by simp⟩
  · next h0 =>
    have hy : ∃ y, Den.mem κ T y := Classical.not_forall_not.1 h0
    cases m with
    | zero =>
      obtain ⟨ys, hl, -, hcov, -⟩ := hm
      obtain ⟨_, h', -⟩ := hcov _ hy.choose_spec
      simp_all
    | succ m => rw [Den.card_eq hm, Den.card_eq (hm.erase (hc T hy)), Nat.add_comm]

/-- FiniteSets.tla: `IsFiniteSet(S) == \E seq \in Seq(S) : \A s \in S : \E n \in 1..Len(seq) : seq[n] = s`. -/
def isFiniteSetDef (S : Expr) : Expr :=
  .bind .ex "seq" (.op "Seq" [S]) (.bind .all "s" S (.bind .ex "n" (.op ".." [.int 1, .op "Len" [.name "seq"]])
    (.op "=" [.op "app" [.name "seq", .name "n"], .name "s"])))

#guard reads "\\E seq \\in Seq(S) : \\A s \\in S : \\E n \\in 1..Len(seq) : seq[n] = s" (isFiniteSetDef (.name "S"))

open Classical in
/-- Of a list of members covering `S`, the members no earlier one is `=`
to: `S` has as many. -/
theorem Den.count_of_cover {κ} {S : Den (.set κ)} (l : List (Den κ)) (hm : ∀ y ∈ l, Den.mem κ S y)
    (hc : ∀ y, Den.mem κ S y → ∃ y' ∈ l, Den.eqv κ y y') : ∃ n, Den.Count κ S n := by
  have : ∀ l : List (Den κ), ∃ ys : List (Den κ), (∀ y ∈ ys, y ∈ l) ∧ (∀ a ∈ l, ∃ y ∈ ys, Den.eqv κ a y) ∧
      ys.Pairwise fun a b => ¬ Den.eqv κ a b := by
    intro l
    induction l with
    | nil => exact ⟨[], by simp, by simp, .nil⟩
    | cons a l ih =>
      obtain ⟨ys, hs, hcv, hp⟩ := ih
      by_cases h : ∃ y ∈ ys, Den.eqv κ a y
      · refine ⟨ys, fun y hy => List.mem_cons_of_mem _ (hs y hy), fun b hb => ?_, hp⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h
        · exact hcv b hb
      · refine ⟨a :: ys, fun y hy => ?_, fun b hb => ?_, List.pairwise_cons.2 ⟨fun y hy e => h ⟨y, hy, e⟩, hp⟩⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hs y hy)
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact ⟨b, List.mem_cons_self, Den.eqv_refl _ _⟩
          · obtain ⟨y, hy, e⟩ := hcv b hb
            exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
  obtain ⟨ys, hs, hcv, hp⟩ := this l
  refine ⟨ys.length, ys, rfl, fun y hy => hm y (hs y hy), fun y hy => ?_, hp⟩
  obtain ⟨y', hy', e⟩ := hc y hy
  obtain ⟨y'', hy'', e'⟩ := hcv y' hy'
  exact ⟨y'', hy'', Den.eqv_trans e e'⟩

/-- `IsFiniteSet(S)` is its definition: `S` has a number of members
just where some `seq` in `[1..k -> S]`, which is `Seq(S)`'s, has each
member of `S` at some `n` in `1..k`, which is `1..Len(seq)`. -/
theorem isFiniteSet_def {κ} (S : Den (.set κ)) :
    (∃ n, Den.Count κ S n) ↔ ∃ k, ∃ g : Den (.fcn κ), Den.recs (keys k) (fun _ => S) g ∧
      ∀ s, Den.mem κ S s → ∃ i ∈ keys k, Den.eqv κ (g.2 i) s := by
  constructor
  · rintro ⟨n, ys, rfl, hm, hc, -⟩
    let at_ : Val → Den κ := fun v => match v with
      | .int i => ys.getD (i - 1).toNat (Den.none κ)
      | _ => Den.none κ
    have hat : ∀ i (h : i < ys.length), at_ (.int ((i + 1 : Nat) : Int)) = ys[i] := by
      intro i h; simp [at_, List.getD_eq_getElem?_getD, h]
    refine ⟨ys.length, (fun v => v ∈ keys ys.length, at_), ⟨fun v => Iff.rfl, fun v hv => ?_⟩, fun s hs => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_keys.1 hv
      show Den.mem κ S (at_ (.int ((i + 1 : Nat) : Int))); rw [hat i hi]; exact hm _ (List.getElem_mem hi)
    · obtain ⟨y, hy, e⟩ := hc s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      exact ⟨_, mem_keys.2 ⟨i, hi, rfl⟩, by show Den.eqv κ (at_ (.int ((i + 1 : Nat) : Int))) s; rw [hat i hi]; exact Den.eqv_symm e⟩
  · rintro ⟨k, g, ⟨-, hg⟩, hc⟩
    refine Den.count_of_cover ((keys k).map g.2) (fun y hy => ?_) fun s hs => ?_
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      exact hg v hv
    · obtain ⟨i, hi, e⟩ := hc s hs
      exact ⟨g.2 i, List.mem_map_of_mem hi, Den.eqv_symm e⟩

end Manyanlib.Ref
