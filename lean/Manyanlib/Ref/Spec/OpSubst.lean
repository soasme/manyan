import Manyanlib.Ref.Spec.Override

/-!
# A substitution of the configuration, as an operator constant

`Op <- Test` in a configuration has `ref` check the module with `Op`
defined as `Test` is (`substDefs`). Where `writtenConsts?` finds no value
for it (`Op` takes arguments, or `Test` is of a state), the module as
written has `Op` an operator constant that means `Test`'s definition, read
in the module as written (`opScope`). `opSubsts?` finds those
definitions; `scopeOf_ops` proves that the definitions with them, and
those without but each bound beneath, mean alike.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U}

/-- The names `D` defines that the configuration substitutes (`N <- y`),
and those of the language it defines: where `overConsts?` has an override
of an operator `Seq <- LimitedSeq` defined, as `Seq(S) == ...`. -/
def substNamesOf (S : List (_root_.String × _root_.String)) (D : List (_root_.String × List _root_.String × Expr)) :
    List _root_.String :=
  (S.map (·.1) ++ reserved).filter fun N => (D.map (·.1)).contains N

/-- The definitions of `D` of the substituted names `S` (`N <- y`), and
`D` without them: where none is a constant of `Γ`, none of them mentions
one of them, and each name one mentions is of the definitions before the
first that does (`scopeOf_ops`). -/
def opSubsts? (Γ : List _root_.String) (S : List (_root_.String × _root_.String))
    (D : List (_root_.String × List _root_.String × Expr)) :
    Option (List (_root_.String × List _root_.String × Expr) × List (_root_.String × List _root_.String × Expr)) :=
  let Ns := substNamesOf S D
  let D' := D.filter fun q => !Ns.contains q.1
  let P := (D'.takeWhile fun q => Ns.all fun N => !mentions? N q.2.2).map (·.1)
  if laterOk? D && decide (D.map (·.1)).Nodup && Ns.all (fun N => !Γ.contains N) &&
      (D.filter fun q => Ns.contains q.1).all (fun q =>
        Ns.all (fun N => !mentions? N q.2.2) && (D'.map (·.1)).all fun z => !mentions? z q.2.2 || P.contains z)
  then some (D.filter fun q => Ns.contains q.1, D') else none

/-- An operator's definition, read in module `m` of `mods` as written with
the constants `κ`: what `modSem` gives its body, its parameters bound. -/
noncomputable def opScope (mods : List Module) (m : Module) (κ : Scope U)
    (ops : List (_root_.String × List _root_.String × Expr)) : Scope U :=
  ops.map fun q => (q.1, M.plainMeaning ((M.defined mods (mods.length + 1) m (κ ++ M.preludeScope)).map (·.2) ++ κ ++
    M.preludeScope) q.2.1 q.2.2)

/-- The constants `Γ`, each its value, and the operator constants `ops`,
each its definition read in `m` as written with `Γ`. -/
noncomputable def writtenScope (ι : _root_.String → U) (Γ : List (_root_.String × Val)) (mods : List Module) (m : Module)
    (ops : List (_root_.String × List _root_.String × Expr)) : Scope U :=
  M.constScope ι Γ ++ M.opScope mods m (M.constScope ι Γ) ops

omit M in
theorem lookup_map_of_mem {α} {f : (_root_.String × List _root_.String × Expr) → α} :
    ∀ {l : List (_root_.String × List _root_.String × Expr)} {q}, (l.map (·.1)).Nodup → q ∈ l →
      (l.map fun q => (q.1, f q)).lookup q.1 = some (f q)
  | p :: l, q, hnd, hq => by
    simp only [List.map_cons, List.lookup]
    rcases List.mem_cons.1 hq with rfl | hq
    · simp
    · have hne : q.1 ≠ p.1 := fun e => (List.nodup_cons.1 hnd).1 (List.mem_map.2 ⟨q, hq, e⟩)
      simp only [beq_false_of_ne hne]
      exact lookup_map_of_mem (List.nodup_cons.1 hnd).2 hq

/-- Definitions with those of `Ns` among them, each mentioning none
after it, and the same without those but each bound beneath to its
definition's meaning in `F`: where `F` looks up what each mentions as
the definitions without them do, and the scopes beneath agree but on
those to come, every name means alike. -/
theorem scopeOf_ops (Ns : List _root_.String) (F : Scope U) :
    ∀ (l : List (_root_.String × List _root_.String × Expr)) {ρc ρw : Scope U},
    (∀ z, (z ∉ Ns ∨ z ∉ l.map (·.1)) → ρc.lookup z = ρw.lookup z) →
    (∀ pre q post, l = pre ++ q :: post → ∀ y, Mentions y q.2.2 → y ∉ post.map (·.1)) →
    (l.map (·.1)).Nodup →
    (∀ q ∈ l, q.1 ∈ Ns → ¬ Mentions q.1 q.2.2 ∧ ρw.lookup q.1 = some (M.plainMeaning F q.2.1 q.2.2) ∧
      Agree (M.scopeOf ρw (l.filter fun q => !Ns.contains q.1)) F q.2.2) →
    ∀ z, (M.scopeOf ρc l).lookup z = (M.scopeOf ρw (l.filter fun q => !Ns.contains q.1)).lookup z
  | [], _, _, h, _, _, _, z => h z (.inr (by simp))
  | (x, ps, d) :: l, ρc, ρw, h, hl, hnd, hop, z => by
    have hnx : x ∉ l.map (·.1) := (List.nodup_cons.1 hnd).1
    have hl' : ∀ pre q post, l = pre ++ q :: post → ∀ y, Mentions y q.2.2 → y ∉ post.map (·.1) :=
      fun pre q post e => hl ((x, ps, d) :: pre) q post (by rw [e]; rfl)
    have hlx : ∀ y, Mentions y d → y ∉ l.map (·.1) := hl [] (x, ps, d) l rfl
    rw [scopeOf_cons]
    by_cases hx : x ∈ Ns
    · have hf : ((x, ps, d) :: l).filter (fun q => !Ns.contains q.1) = l.filter fun q => !Ns.contains q.1 := by
        simp [hx]
      rw [hf]
      obtain ⟨hxd, hxw, hag⟩ := hop (x, ps, d) (.head _) hx
      rw [hf] at hag
      refine scopeOf_ops Ns F l (fun y hy => ?_) hl' (List.nodup_cons.1 hnd).2
        (fun q hq hqN => hop q (.tail _ hq) hqN |>.imp_right fun h => ⟨h.1, by rw [← hf]; exact h.2⟩) z
      simp only [List.lookup]
      by_cases hyx : y = x
      · subst hyx
        simp only [beq_self_eq_true]
        rw [hxw, meaningOf_plain hxd]
        refine congrArg some (plainMeaning_congr fun w hw => ?_)
        have hwl := hlx w hw
        rw [h w (.inr (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => hxd (e ▸ hw), hwl⟩)),
          ← hag w hw, scopeOf_lookup (by
            intro hm
            obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
            exact hwl (List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, e⟩))]
      · simp only [beq_false_of_ne hyx]
        exact h y (hy.imp id fun hy' => by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hyx, hy'⟩)
    · have hf : ((x, ps, d) :: l).filter (fun q => !Ns.contains q.1) =
          (x, ps, d) :: l.filter fun q => !Ns.contains q.1 := by
        simp [hx]
      rw [hf, scopeOf_cons]
      have hc : M.meaningOf ρc x ps d = M.meaningOf ρw x ps d := meaningOf_congr fun w hw => by
        by_cases hwx : w = x
        · exact h w (.inl (hwx ▸ hx))
        · exact h w (.inr (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hwx, hlx w hw⟩))
      rw [hc]
      refine scopeOf_ops Ns F l (fun y hy => ?_) hl' (List.nodup_cons.1 hnd).2 (fun q hq hqN => ?_) z
      · simp only [List.lookup]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [beq_false_of_ne hyx]
          exact h y (hy.imp id fun hy' => by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hyx, hy'⟩)
      · obtain ⟨h1, h2, h3⟩ := hop q (.tail _ hq) hqN
        have hqx : q.1 ≠ x := fun e => hx (e ▸ hqN)
        refine ⟨h1, ?_, ?_⟩
        · simp only [List.lookup, beq_false_of_ne hqx]; exact h2
        · rw [hf, scopeOf_cons] at h3; exact h3

/-- The definitions `fm`, `m`'s flattening, makes of its instances'
substitutions, `I!$v == e`, where `e` mentions none of them: each name
and expression. -/
def substLets (mods : List Module) (m fm : Module) : List (_root_.String × Expr) :=
  let bad := m.instances.flatMap (instSubsts mods mods.length)
  fm.defs.filterMap fun q =>
    if bad.contains q.1 && q.2.1.isEmpty && bad.all (fun z => !mentions? z q.2.2) then some (q.1, q.2.2) else none

/-- `e` with each of `B` it mentions defined around it: `LET y == b IN e`. -/
def wrapLets (B : List (_root_.String × Expr)) (e : Expr) : Expr :=
  (B.filter fun p => mentions? p.1 e).foldr (fun p acc => .letIn p.1 [] p.2 acc) e

/-- Whether `B`'s names are apart, none of `avoid`, and none of its
expressions mentions one. -/
def letsOk? (avoid : List _root_.String) (B : List (_root_.String × Expr)) : Bool :=
  decide (B.map (·.1)).Nodup && B.all (fun p => !avoid.contains p.1) && B.all fun p => B.all fun q => !mentions? q.1 p.2

omit M in
/-- What `e` mentions, but the names of the `LET`s around it, those mention. -/
theorem mentions_lets {z : _root_.String} {e : Expr} (hz : Mentions z e) :
    ∀ B : List (_root_.String × Expr), z ∉ B.map (·.1) → Mentions z (B.foldr (fun p acc => .letIn p.1 [] p.2 acc) e)
  | [], _ => hz
  | p :: B, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact .letBody h.1 (mentions_lets hz B h.2)

theorem scopeOf_lookup_def {ρ : Scope U} {A post : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    {b : Expr} (hy : y ∉ post.map (·.1)) :
    (M.scopeOf ρ (A ++ (y, [], b) :: post)).lookup y = some (.exp (M.den (M.scopeOf ρ A) b)) := by
  rw [scopeOf_append, scopeOf_cons, scopeOf_lookup hy]
  simp [List.lookup, meaningOf]

/-- Definitions `LET y == b IN` around `e`, each `y == b` one of `D`'s,
mean nothing new in `D`: where none of the `b` mentions a `y`, and the
bindings `P` above bind no `y` nor what a `b` mentions. -/
theorem den_lets {ρ : Scope U} {D : List (_root_.String × List _root_.String × Expr)} (hl : Later D)
    (hnd : (D.map (·.1)).Nodup) (e : Expr) :
    ∀ (B : List (_root_.String × Expr)) (P : Scope U), (∀ p ∈ B, (p.1, [], p.2) ∈ D) → (B.map (·.1)).Nodup →
      (∀ p ∈ B, ∀ q ∈ B, ¬ Mentions q.1 p.2) →
      (∀ p ∈ B, p.1 ∉ P.map (·.1) ∧ ∀ z, Mentions z p.2 → z ∉ P.map (·.1)) →
      M.den (P ++ M.scopeOf ρ D) (B.foldr (fun p acc => .letIn p.1 [] p.2 acc) e) = M.den (P ++ M.scopeOf ρ D) e
  | [], _, _, _, _, _ => rfl
  | (y, b) :: B, P, hD, hBn, hm, hP => by
    simp only [List.foldr_cons]
    rw [den_letIn_nil]
    have hyB : y ∉ B.map (·.1) := (List.nodup_cons.1 hBn).1
    rw [show (y, Meaning.exp (M.den (P ++ M.scopeOf ρ D) b)) :: (P ++ M.scopeOf ρ D) =
      ((y, Meaning.exp (M.den (P ++ M.scopeOf ρ D) b)) :: P) ++ M.scopeOf ρ D from rfl]
    rw [den_lets hl hnd e B _ (fun p hp => hD p (.tail _ hp)) (List.nodup_cons.1 hBn).2
      (fun p hp q hq => hm p (.tail _ hp) q (.tail _ hq)) (fun p hp => ?_)]
    · refine den_agree e fun z hz => ?_
      simp only [List.cons_append, List.lookup]
      by_cases hzy : z = y
      · subst hzy
        simp only [beq_self_eq_true]
        obtain ⟨A, post, hAD⟩ := List.append_of_mem (hD (z, b) (.head _))
        obtain ⟨-, hpost, -⟩ := names_split hAD hnd
        obtain ⟨hl1, hl2⟩ := hl A (z, [], b) post hAD
        rw [List.lookup_append, lookup_of_not_mem (hP (z, b) (.head _)).1, Option.none_or, hAD,
          scopeOf_lookup_def hpost]
        refine congrArg (some ∘ Meaning.exp) (den_agree b fun w hw => ?_)
        have hwP := (hP (z, b) (.head _)).2 w hw
        have hwz : w ≠ z := fun e => hl2 rfl (e ▸ hw)
        have hwpost : w ∉ post.map (·.1) := fun h' => hl1 w h' ⟨hw, by simp⟩
        rw [List.lookup_append, lookup_of_not_mem hwP, Option.none_or, scopeOf_append, scopeOf_cons,
          scopeOf_lookup hwpost]
        simp only [List.lookup, beq_false_of_ne hwz]
      · simp only [beq_false_of_ne hzy]
    · have hpy : p.1 ≠ y := fun e => hyB (e ▸ List.mem_map_of_mem hp)
      refine ⟨fun h' => ?_, fun z hz h' => ?_⟩
      · simp only [List.map_cons, List.mem_cons] at h'
        exact h'.elim hpy (hP p (.tail _ hp)).1
      · simp only [List.map_cons, List.mem_cons] at h'
        rcases h' with rfl | h'
        · exact hm p (.tail _ hp) (z, b) (.head _) hz
        · exact (hP p (.tail _ hp)).2 z hz h'

/-- The constants `Γ`, each a value, and the operator constants `ops`, none
of them a constant, are a `ValScope`. -/
theorem valScope_writtenScope {ι : _root_.String → U} {Γ : List (_root_.String × Val)} {mods : List Module} {m : Module}
    {ops : List (_root_.String × List _root_.String × Expr)} (hd : ∀ q ∈ ops, q.1 ∉ Γ.map (·.1)) :
    ValScope (M.writtenScope ι Γ mods m ops) (Γ.map (·.1)) (ops.map (·.1)) := fun y => by
  unfold writtenScope
  rcases constScope_val (M := M) (ι := ι) (Γ := Γ) y with ⟨hy, d, hd'⟩ | ⟨h0, -⟩ | ⟨hy0, -, hn⟩
  · exact .inl ⟨hy, d, by rw [List.lookup_append, hd']; rfl⟩
  · cases h0
  · by_cases hy : y ∈ ops.map (·.1)
    · have hyΓ : y ∉ Γ.map (·.1) := fun h' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact hd q hq h'
      obtain ⟨a, ha⟩ := lookup_some_of_mem (l := M.opScope mods m (M.constScope ι Γ) ops) (x := y)
        (by simpa [opScope, List.map_map, Function.comp_def] using hy)
      exact .inr (.inl ⟨hy, hyΓ, a, by rw [List.lookup_append, constScope_none hyΓ, Option.none_or, ha]⟩)
    · refine .inr (.inr ⟨hy0, hy, ?_⟩)
      rw [List.lookup_append, hn, Option.none_or]
      exact lookup_of_not_mem (by simpa [opScope, List.map_map, Function.comp_def] using hy)

/-- `written_in` with the substitutions `writtenConsts?` leaves as
definitions bound as operator constants (`opSubsts?`): where `writtenOk?`
holds of `e` and of each of their definitions, `e` means in `m` as
written with `writtenScope`, and bindings `P` above, what it means in `D`
with `Γ`. -/
theorem written_ops_in (hM : M.Axioms) {ι : _root_.String → U} {val : Expr → Option Val}
    {mods : List Module} {m fm : Module} {D D' D'' ops : List (_root_.String × List _root_.String × Expr)}
    {Γ vs : List (_root_.String × Val)} {Ns : List _root_.String} {O S : List (_root_.String × _root_.String)}
    (hval : ∀ d v, val d = some v → ∀ m, M.den (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D) d m = M.ofVal ι v)
    (hfl : flattenParts mods m [] (mods.length + 1) = .ok fm)
    (hcs : writtenConsts? val (Γ.map (·.1)) Ns O D = some (vs, D'))
    (hops : opSubsts? ((Γ ++ vs).map (·.1)) S D' = some (ops, D''))
    (hob : ops.all (fun q => writtenOk? mods m fm D'' ((Γ ++ vs).map (·.1)) [] O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m fm) = true)
    {e : Expr} (h : writtenOk? mods m fm D'' ((Γ ++ vs).map (·.1)) (ops.map (·.1)) O (wrapLets (substLets mods m fm) e) = true)
    (P : Scope U) (hP : ∀ p ∈ substLets mods m fm, p.1 ∉ P.map (·.1) ∧ ∀ z, Mentions z p.2 → z ∉ P.map (·.1)) :
    M.den (P ++ ((M.defined mods (mods.length + 1) m (M.writtenScope ι (Γ ++ vs) mods m ops ++ M.preludeScope)).map (·.2) ++
      M.writtenScope ι (Γ ++ vs) mods m ops ++ M.preludeScope)) (wrapLets (substLets mods m fm) e) =
      M.den (P ++ M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D) e := by
  have hs := scopeOf_writtenConsts hval hcs
  unfold opSubsts? at hops
  dsimp only at hops
  split at hops
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hops
    obtain ⟨rfl, rfl⟩ := hops
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hl, hnd⟩, hΓ⟩, hq⟩ := hc
    have hnd : (D'.map (·.1)).Nodup := of_decide_eq_true hnd
    -- the names substituted, `Ns'`, each defined in `D'`
    have hNs : ∀ z, z ∈ substNamesOf S D' → z ∈ D'.map (·.1) := fun z hz => by
      simpa using (List.mem_filter.1 hz).2
    have hops' : ∀ q, q ∈ D'.filter (fun q => (substNamesOf S D').contains q.1) ↔ q ∈ D' ∧ q.1 ∈ substNamesOf S D' := fun q => by
      simp [List.mem_filter]
    have hκ0 : (M.constScope ι (Γ ++ vs)).map (·.1) = (Γ ++ vs).map (·.1) := by unfold constScope; rw [List.map_map]; rfl
    have hoS : ∀ z, z ∉ substNamesOf S D' →
        (M.opScope mods m (M.constScope ι (Γ ++ vs)) (D'.filter fun q => (substNamesOf S D').contains q.1)).lookup z = none :=
      fun z hz => lookup_of_not_mem fun hm => by
        simp only [opScope, List.map_map, List.mem_map, Function.comp_def] at hm
        obtain ⟨q, hq', rfl⟩ := hm
        exact hz ((hops' q).1 hq').2
    -- scopes beneath alike but at the substituted names
    have hbase : ∀ z, z ∉ substNamesOf S D' → (M.constScope ι (Γ ++ vs) ++ M.preludeScope).lookup z =
        (M.writtenScope ι (Γ ++ vs) mods m (D'.filter fun q => (substNamesOf S D').contains q.1) ++ M.preludeScope).lookup z :=
      fun z hz => by
        rw [writtenScope, List.append_assoc]
        refine lookup_append_congr _ fun _ => ?_
        rw [List.lookup_append, hoS z hz]; rfl
    have hD'' : ((D'.filter fun q => !(substNamesOf S D').contains q.1).map (·.1)).Nodup :=
      List.Nodup.sublist (List.filter_sublist.map _) hnd
    have hw := h
    simp only [writtenOk?, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨hap, hfm⟩, hfo⟩, hav⟩ := hw
    have hκ' : ValScope (M.writtenScope ι (Γ ++ vs) mods m (D'.filter fun q => (substNamesOf S D').contains q.1))
        ((Γ ++ vs).map (·.1)) ((D'.filter fun q => (substNamesOf S D').contains q.1).map (·.1)) :=
      valScope_writtenScope fun q hq h' => by
        have := List.all_eq_true.1 hΓ q.1 ((hops' q).1 hq).2
        rw [List.contains_iff_mem.2 h'] at this; cases this
    rw [writtenFlat?_at (.inl hκ') hfl hfo P]
    -- the `LET`s of the instances' substitutions mean nothing new in ref's definitions
    obtain ⟨hndu, hfmD, hlu⟩ := writtenFlat?_defs hfo
    simp only [List.all_eq_true] at hfmD
    simp only [letsOk?, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlb
    obtain ⟨⟨hlb1, hlbO⟩, hlb2⟩ := hlb
    -- what `e` mentions is overridden by none of `O`: a `LET`'s name by `letsOk?`, else by `writtenOk?`
    have hav : ∀ z, Mentions z e → z ∉ O.map (·.1) := fun z hz hO => by
      by_cases hzB : z ∈ ((substLets mods m fm).filter fun p => mentions? p.1 e).map (·.1)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hzB
        have := hlbO p (List.mem_filter.1 hp).1
        rw [List.contains_iff_mem.2 hO] at this; cases this
      · exact avoids?_sound hav z (by unfold wrapLets; exact mentions_lets hz _ hzB) (by simpa using hO)
    unfold wrapLets
    rw [den_lets (laterUses?_sound hlu) hndu e _ P
      (fun p hp => by
        obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.1 (List.mem_filter.1 hp).1
        split at hqe
        · next hc =>
          simp only [Option.some.injEq] at hqe
          subst hqe
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
          have : q = (q.1, [], q.2.2) := by rw [← hc.1.2]
          rw [← this]; exact hasDef?_sound (hfmD q hq)
        · cases hqe)
      (List.Nodup.sublist (List.filter_sublist.map _) hlb1)
      (fun p hp q hq hm => by
        have := hlb2 p (List.mem_filter.1 hp).1 q (List.mem_filter.1 hq).1
        rw [mentions?_complete hm] at this; cases this)
      (fun p hp => hP p (List.mem_filter.1 hp).1),
      ← scopeOf_forms hM (onePointFree_val hκ' (Bool.and_eq_true _ _ ▸ hfm).1) hap (Bool.and_eq_true _ _ ▸ hfm).2]
    refine den_agree e (Agree.append (fun z hz => ?_) P)
    rw [hs z (hav z hz)]
    refine (scopeOf_ops (substNamesOf S D') (M.scopeOf (M.constScope ι (Γ ++ vs) ++ M.preludeScope)
      (D'.filter fun q => !(substNamesOf S D').contains q.1)) D'
      (fun y hy => hbase y (hy.elim id fun h' h'' => h' (hNs y h'')))
      (fun pre q post e y hy hp => (laterOk?_sound hl pre q post e).1 y hp hy) hnd (fun q hqD hqN => ?_) z).symm
    have hqo : q ∈ D'.filter (fun q => (substNamesOf S D').contains q.1) := (hops' q).2 ⟨hqD, hqN⟩
    have hq1 := List.all_eq_true.1 hq q hqo
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hq1
    obtain ⟨hqa, hqb⟩ := hq1
    have hnm : ∀ N ∈ substNamesOf S D', ¬ Mentions N q.2.2 := fun N hN hm => by
      have := hqa N hN; rw [mentions?_complete hm] at this; cases this
    -- `writtenOk?` of the definition: read as written, it means what it does in `D'` without them
    have hden : ∀ P, M.den (P ++ ((M.defined mods (mods.length + 1) m (M.constScope ι (Γ ++ vs) ++ M.preludeScope)).map (·.2) ++
        M.constScope ι (Γ ++ vs) ++ M.preludeScope)) q.2.2 = M.den (P ++ M.scopeOf (M.constScope ι (Γ ++ vs) ++ M.preludeScope)
          (D'.filter fun q => !(substNamesOf S D').contains q.1)) q.2.2 := fun P => by
      have hw' := List.all_eq_true.1 hob q hqo
      simp only [writtenOk?, Bool.and_eq_true] at hw'
      have hfm' := Bool.and_eq_true _ _ ▸ hw'.1.1.2
      rw [writtenFlat?_at (.inl constScope_val) hfl hw'.1.2 P,
        ← scopeOf_forms hM (onePointFree_val constScope_val hfm'.1) hap hfm'.2]
    refine ⟨hnm q.1 hqN, ?_, fun w hw => ?_⟩
    · have hqΓ : q.1 ∉ (M.constScope ι (Γ ++ vs)).map (·.1) := by
        rw [hκ0]; intro hm
        have := List.all_eq_true.1 hΓ q.1 hqN
        rw [List.contains_iff_mem.2 hm] at this; cases this
      rw [writtenScope, List.append_assoc, List.lookup_append, lookup_of_not_mem hqΓ, Option.none_or,
        List.lookup_append, opScope,
        lookup_map_of_mem (List.Nodup.sublist (List.filter_sublist.map _) hnd) hqo, Option.some_or]
      refine congrArg some ?_
      unfold plainMeaning
      split
      · simpa using congrArg Meaning.exp (hden [])
      · exact congrArg Meaning.op (funext fun as => hden _)
    · -- what the definition mentions is of the definitions before the first that mentions a substituted name
      have hwN : w ∉ substNamesOf S D' := fun h' => hnm w h' hw
      by_cases hwD : w ∈ (D'.filter fun q => !(substNamesOf S D').contains q.1).map (·.1)
      · have hwP := (hqb w hwD).resolve_left (by rw [mentions?_complete hw]; simp)
        rw [List.contains_iff_mem] at hwP
        rw [← List.takeWhile_append_dropWhile (p := fun q => (substNamesOf S D').all fun N => !mentions? N q.2.2)
          (l := D'.filter fun q => !(substNamesOf S D').contains q.1)] at hD'' ⊢
        rw [scopeOf_append, scopeOf_append]
        have hwR : w ∉ (List.dropWhile (fun q => (substNamesOf S D').all fun N => !mentions? N q.2.2)
            (D'.filter fun q => !(substNamesOf S D').contains q.1)).map (·.1) := by
          rw [List.map_append] at hD''
          exact fun h' => (List.nodup_append.1 hD'').2.2 _ hwP _ h' rfl
        rw [scopeOf_lookup hwR, scopeOf_lookup hwR]
        refine scopeOf_agree_later (· ∉ substNamesOf S D') _ (fun y hy => (hbase y hy).symm)
          (fun pre q' post e y hy => .inl fun hyN => ?_) w (.inr hwP)
        have hq' : q' ∈ List.takeWhile (fun q => (substNamesOf S D').all fun N => !mentions? N q.2.2)
            (D'.filter fun q => !(substNamesOf S D').contains q.1) := by rw [e]; simp
        have := List.all_eq_true.1 (List.all_eq_true.1 List.all_takeWhile q' hq') y hyN
        rw [mentions?_complete hy] at this; cases this
      · rw [scopeOf_lookup hwD, scopeOf_lookup hwD]
        exact (hbase w hwN).symm
  · cases hops

end Manyanlib.Ref.Spec.Model
