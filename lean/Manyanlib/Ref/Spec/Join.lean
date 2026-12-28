import Manyanlib.Ref.Spec.Agree
import Manyanlib.Ref.Spec.TwinMod
import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpSubst

/-!
# What ref reads of an instance's `ENABLED` is `modSem`'s

ref checks the flattening `fm` of a module as written, where an instance's
`ENABLED` is marked (`Expr.instEnabled`); the flattening `fm'` of the
module with its instantiated modules replaced by their twins (§17.8) has
no mark. Where the two agree on what a marked `ENABLED`'s twin reads,
`atomIn` over `fm` is what the definition means in the module as written
(`atomIn_eq_modSem`).

`modSem_eq_unmarked` is of every expression, over `fm`'s definitions
unmarked; `atomIn_eq_twin` is that ref reads a marked `ENABLED` as its
unmarked one, with values for its parameters, and `atomIn_eq_modSem` the
two of a definition that is one. That ref's evaluator reads a mark so
elsewhere, under a connective or with an argument left unevaluated, is not
proved. That its twin reads no marked variable's current value
(`FrameIn`) is decided (`framed?`). No verdict theorem admits a marked
`ENABLED`: `AtomE.enabled` is of a `Core` expression.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- Whether `e` mentions none of `bad`. -/
def clean? (bad : List _root_.String) (e : Expr) : Bool :=
  (allNames e).all fun z => !mentions? z e || !bad.contains z

theorem clean?_sound {bad : List _root_.String} {e : Expr} (h : clean? bad e = true) {z : _root_.String}
    (hz : Mentions z e) : z ∉ bad := by
  have := (List.all_eq_true.1 h) z (mentions_allNames hz)
  rw [mentions?_complete hz] at this
  simpa using this

/-- The names that may mean other than the same in two lists of definitions:
`bad`'s, those defined otherwise, and those that mention one. -/
def differ : List (_root_.String × List _root_.String × Expr) → List (_root_.String × List _root_.String × Expr) →
    List _root_.String → List _root_.String
  | p :: a, q :: b, bad => differ a b (if p.2.2.same q.2.2 && clean? bad p.2.2 then bad else p.1 :: bad)
  | _, _, bad => bad

theorem scopeOf_differ : ∀ (a b : List (_root_.String × List _root_.String × Expr)) (bad : List _root_.String)
    (ρ ρ' : Scope U), a.map (fun q => (q.1, q.2.1)) = b.map (fun q => (q.1, q.2.1)) →
    (∀ z, z ∉ bad → ρ.lookup z = ρ'.lookup z) → ∀ z, z ∉ differ a b bad →
    (M.scopeOf ρ a).lookup z = (M.scopeOf ρ' b).lookup z
  | [], [], _, _, _, _, h, z, hz => h z hz
  | [], _ :: _, _, _, _, hk, _, _, _ => by cases hk
  | _ :: _, [], _, _, _, hk, _, _, _ => by cases hk
  | (x, ps, d) :: a, (y, qs, e) :: b, bad, ρ, ρ', hk, h, z, hz => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    rw [scopeOf_cons, scopeOf_cons]
    refine scopeOf_differ a b _ _ _ hk (fun w hw => ?_) z hz
    split at hw
    · next hs =>
      rw [Bool.and_eq_true] at hs
      cases Expr.eq_of_same _ hs.1
      have hm : M.meaningOf ρ x ps d = M.meaningOf ρ' x ps d :=
        meaningOf_congr fun v hv => h v (clean?_sound hs.2 hv)
      simp only [List.lookup, hm]
      split
      · rfl
      · exact h w hw
    · rw [List.mem_cons, not_or] at hw
      simp only [List.lookup, beq_false_of_ne hw.1]
      exact h w hw.2

/-- Whether two lists of definitions name the same, and `t` mentions none that
may differ. -/
def agreeOn? (a b : List (_root_.String × List _root_.String × Expr)) (t : Expr) : Bool :=
  a.map (fun q => (q.1, q.2.1)) == b.map (fun q => (q.1, q.2.1)) && clean? (differ a b []) t

theorem den_agreeOn {a b : List (_root_.String × List _root_.String × Expr)} {t : Expr} (h : agreeOn? a b t = true)
    (ha : Later a) (hb : Later b) (ρ : Scope U) :
    M.den (M.scopeRec ρ a) t = M.den (M.scopeRec ρ b) t := by
  rw [agreeOn?, Bool.and_eq_true, beq_iff_eq] at h
  rw [scopeRec_flat ha, scopeRec_flat hb]
  exact den_agree t fun z hz => scopeOf_differ a b [] ρ ρ h.1 (fun _ _ => rfl) z (clean?_sound h.2 hz)

/-- A definition without parameters means its body, where no definition
mentions one after it, nor itself. -/
theorem den_name_def {defs : List (_root_.String × List _root_.String × Expr)} {y : _root_.String} {b : Expr}
    (hd : (y, [], b) ∈ defs) (hl : Later defs) (hnd : (defs.map (·.1)).Nodup) (ρ : Scope U) :
    M.den (M.scopeOf ρ defs) (.name y) = M.den (M.scopeOf ρ defs) b := by
  obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 hd
  have hy : y ∉ post.map (·.1) := by
    rw [e, List.map_append, List.map_cons] at hnd
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  obtain ⟨h1, h2⟩ := hl pre (y, [], b) post e
  have hb : M.den (M.scopeOf ρ defs) b = M.den (M.scopeOf ρ pre) b := by
    refine den_agree b fun z hz => ?_
    rw [e, scopeOf_append, scopeOf_lookup]
    rw [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun c => h2 rfl (c ▸ hz), fun c => h1 z c ⟨hz, by simp⟩⟩
  rw [hb, den, e, scopeOf_lookup_def hy]

/-- The names `e` reads now: `namesIn`, but of no primed expression. -/
def nowNames : Expr → List _root_.String
  | .bool _ | .int _ | .str _ => []
  | .lambda ps e => ps ++ nowNames e
  | .name y => [y]
  | .op o args => if o = "'" ∧ args.length = 1 then [] else o :: args.attach.flatMap fun ⟨a, _⟩ => nowNames a
  | .bind _ y s body => "SelectSeq" :: y :: nowNames s ++ nowNames body
  | .letIn y ps d body => y :: ps ++ nowNames d ++ nowNames body
  | .record fs => fs.attach.flatMap fun ⟨fe, _⟩ => nowNames fe.2
  | .recordSet fs => fs.attach.flatMap fun ⟨fe, _⟩ => nowNames fe.2
  | .except f us => nowNames f ++
      us.attach.flatMap fun ⟨q, _⟩ => (q.1.attach.flatMap fun ⟨k, _⟩ => nowNames k) ++ nowNames q.2
  | .case arms other => (arms.attach.flatMap fun ⟨a, _⟩ => nowNames a.1 ++ nowNames a.2) ++
      match other with
      | some o => nowNames o
      | none => []
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›; cases q;
       simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

theorem nowMentions_nowNames {z : _root_.String} {e : Expr} (h : NowMentions z e) : z ∈ nowNames e := by
  induction h with
  | name => rw [nowNames]; simp
  | op hz => rw [nowNames, if_neg (fun c => hz c.1)]; simp
  | @arg o args a ha _ hn ih =>
    rw [nowNames, if_neg hn]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, List.mem_attach _ _, ih⟩)
  | bindName e => rw [nowNames]; simp [e]
  | bindSet _ ih => rw [nowNames]; simp [ih]
  | bindBody _ _ ih => rw [nowNames]; simp [ih]
  | select e => rw [nowNames]; simp [e]
  | letName e => rw [nowNames]; simp [e]
  | param hp => rw [nowNames]; simp [hp]
  | letDef _ ih => rw [nowNames]; simp [ih]
  | letBody _ _ ih => rw [nowNames]; simp [ih]
  | @field fs fe hf _ ih => rw [nowNames]; exact List.mem_flatMap.2 ⟨⟨fe, hf⟩, List.mem_attach _ _, ih⟩
  | @fieldSet fs fe hf _ ih => rw [nowNames]; exact List.mem_flatMap.2 ⟨⟨fe, hf⟩, List.mem_attach _ _, ih⟩
  | exceptFcn _ ih => rw [nowNames]; exact List.mem_append_left _ ih
  | @exceptKey f us q k hq hk _ ih =>
    rw [nowNames]; refine List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨q, hq⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨k, hk⟩, List.mem_attach _ _, ih⟩)
  | @exceptVal f us q hq _ ih =>
    rw [nowNames]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨q, hq⟩, List.mem_attach _ _, List.mem_append_right _ ih⟩)
  | @guard arms other a ha _ ih =>
    cases other <;> (rw [nowNames]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, List.mem_attach _ _, List.mem_append_left _ ih⟩))
  | @arm arms other a ha _ ih =>
    cases other <;> (rw [nowNames]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, List.mem_attach _ _, List.mem_append_right _ ih⟩))
  | other _ ih => rw [nowNames]; exact List.mem_append_right _ ih
  | lamParam hp => rw [nowNames]; exact List.mem_append_left _ hp
  | lamBody _ ih => rw [nowNames]; exact List.mem_append_right _ ih

/-- The names whose meaning may differ with a marked variable's current
value: those of `bad`, and each definition that reads a marked name or `'`,
applies itself, or mentions one of these. -/
def unframed : List (_root_.String × List _root_.String × Expr) → List _root_.String → List _root_.String
  | q :: l, bad => unframed l (if defFrame? marked? q && !mentions? q.1 q.2.2 && clean? bad q.2.2 then bad
      else q.1 :: bad)
  | [], bad => bad

theorem lookup_filter_bad {bad : List _root_.String} {z : _root_.String} :
    ∀ (ρ : Scope U), (ρ.filter fun p => !bad.contains p.1).lookup z = if z ∈ bad then none else ρ.lookup z
  | [] => by simp
  | (x, v) :: ρ => by
    rw [List.filter_cons]
    by_cases hx : x ∈ bad
    · rw [if_neg (by simpa using hx), lookup_filter_bad ρ]
      split
      · rfl
      · next hz =>
        rw [List.lookup_cons, beq_false_of_ne (fun c => hz (by rw [c]; exact hx))]
    · rw [if_pos (by simpa using hx), List.lookup_cons, List.lookup_cons, lookup_filter_bad ρ]
      split
      · next e =>
        rw [beq_iff_eq] at e; subst e; rw [if_neg hx]
      · rfl

theorem scopeOf_unframed : ∀ (l : List (_root_.String × List _root_.String × Expr)) (bad : List _root_.String)
    (ρ : Scope U), (∀ x ∉ bad, ∀ v, ρ.lookup x = some v → RespMeaning (fun z => marked? z = true) v) →
    ρ.lookup "'" = none → (∀ q ∈ l, q.1 ≠ "'") →
    ∀ x ∉ unframed l bad, ∀ v, (M.scopeOf ρ l).lookup x = some v → RespMeaning (fun z => marked? z = true) v
  | [], _, _, h, _, _, x, hx, v, e => h x hx v e
  | (y, ps, d) :: l, bad, ρ, h, h', hn, x, hx, v, e => by
    rw [scopeOf_cons] at e
    refine scopeOf_unframed l _ _ (fun w hw u hu => ?_) ?_ (fun q hq => hn q (.tail _ hq)) x hx v e
    · split at hw
      · next hs =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
        rw [List.lookup_cons] at hu
        split at hu
        · cases hu
          let ρ' := ρ.filter fun p => !bad.contains p.1
          have hρ' : AllResp (fun z => marked? z = true) ρ' := fun a b hab => by
            rw [lookup_filter_bad] at hab
            split at hab
            · cases hab
            · next ha => exact h a ha b hab
          have h'' : ρ'.lookup "'" = none := by rw [lookup_filter_bad, h']; simp
          have hm : M.meaningOf ρ y ps d = M.meaningOf ρ' y ps d :=
            meaningOf_congr fun a ha => by rw [lookup_filter_bad, if_neg (clean?_sound hs.2 ha)]
          have hself : ¬ Mentions y d ∨ y ∈ ps :=
            .inl fun c => by rw [mentions?_complete c] at hs; exact absurd hs.1.2 (by simp)
          have := (scopeOf_frame (M := M) [(y, ps, d)] ρ' (by simpa using hs.1.1)
            (by simpa using hself) hρ' h'').1
          rw [hm]
          exact this y _ (by rw [scopeOf_cons]; simp [scopeOf])
        · exact h w hw u hu
      · rw [List.mem_cons, not_or] at hw
        rw [List.lookup_cons, beq_false_of_ne hw.1] at hu
        exact h w hw.2 u hu
    · rw [List.lookup_cons, beq_false_of_ne (Ne.symm (hn _ (.head _)))]
      exact h'

/-- Whether `t` reads now no marked name, nor one whose meaning may differ
with a marked variable's current value. -/
def framed? (defs : List (_root_.String × List _root_.String × Expr)) (t : Expr) : Bool :=
  defs.all (·.1 != "'") && (nowNames t).all fun z => z != "'" && !marked? z && !(unframed defs []).contains z

theorem frameIn_of_framed {defs : List (_root_.String × List _root_.String × Expr)} {t : Expr} {κ : Scope U}
    (h : framed? defs t = true) (hκ : AllResp (fun z => marked? z = true) κ) (hκ' : κ.lookup "'" = none) :
    FrameIn (fun z => marked? z = true) (M.scopeOf (κ ++ M.preludeScope) defs) t := by
  simp only [framed?, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨hn, ht⟩ := h
  have h0 : (κ ++ M.preludeScope).lookup "'" = none := by
    rw [List.lookup_append, hκ', Option.none_or]; exact preludeScope_frame.2
  have hdef : "'" ∉ defs.map (·.1) := fun c => by
    obtain ⟨q, hq, e⟩ := List.mem_map.1 c
    exact hn q hq e
  refine ⟨by rw [scopeOf_lookup hdef]; exact h0, fun c => (ht _ (nowMentions_nowNames c)).1.1 rfl,
    fun x hx => ?_⟩
  obtain ⟨⟨-, hm⟩, hu⟩ := ht x (nowMentions_nowNames hx)
  refine ⟨fun _ c => absurd (hm.symm.trans c) (by decide), fun v e => ?_⟩
  refine scopeOf_unframed defs [] _ (fun a _ b hab => ?_) h0 hn x (by simpa using hu) v e
  exact AllResp.append hκ preludeScope_frame.1 a b hab

/-- Definitions with each marked `ENABLED $in(a, tup, T)` as `ENABLED T`. -/
def unmarkedDefs (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × List _root_.String × Expr) :=
  defs.map fun q => (q.1, q.2.1, q.2.2.unmarked)

/-- Where ref's flattening `fm`, unmarked, is the flattening `fm'` of the
module with its instantiated modules twinned, each expression `e` means in
the module as written what it means in `fm`'s definitions unmarked: under
any connective, of any definition and argument, `Try(q' = 2)` of
`Try(A) == ENABLED (q' = 1 /\ A)` among them. -/
theorem modSem_eq_unmarked {mods : List Module} {k : _root_.Nat} {m fm fm' : Module} {κ : Scope U}
    {Γ Θ : List _root_.String} {chk : Bool} (T : List _root_.String)
    (htw : twins? T mods (k + 1) m = true) (hκ : ValScope κ Γ Θ)
    (hfl : flattenParts (mods.map (twinNamed T mods)) m [] (k + 1) chk = .ok fm') {e : Expr}
    (hok : flatOk? (mods.map (twinNamed T mods)) k m fm' fm'.defs Γ Θ e = true)
    (h : sameDefs? (unmarkedDefs fm.defs) fm'.defs = true) :
    M.modSem mods (k + 1) m κ e = M.sem κ (unmarkedDefs fm.defs) e := by
  rw [← modSem_twin T mods (k + 1) m htw, modSem_flatOk hκ hfl hok, sameDefs?_sound h]

/-- ref's reading of a marked `ENABLED`, its parameters bound to the values
`ρ` gives them, is what the twin's `ENABLED` means in the twinned
flattening, which is `modSem`'s (`modSem_flatOk`, `modSem_twin`). -/
theorem atomIn_eq_twin {κ : Scope U} {ι : _root_.String → U}
    {D D' : List (_root_.String × List _root_.String × Expr)} {ρ : Env}
    {a tup t : Expr} {xs : List (_root_.String × _root_.String)}
    (hρ : ∀ p ∈ vals ρ, p.1 ≠ "'")
    (hl : laterUses? D = true) (hl' : laterUses? D' = true)
    (hag : agreeOn? D D' (.op "ENABLED" [t]) = true)
    (hm : enabledMarks (.op "$in" [a, tup, t]) = some (xs, t)) (hxs : ∀ p ∈ xs, marked? p.1 = true)
    (hF : framed? D t = true) (hκF : AllResp (fun z => marked? z = true) κ) (hκ' : κ.lookup "'" = none)
    (hE : (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) D).lookup "ENABLED" = none)
    (s : Moment U) :
    atomIn M ι κ D ρ (.op "ENABLED" [.op "$in" [a, tup, t]]) s = semIn M ι κ D' ρ (.op "ENABLED" [t]) s := by
  have hF' : FrameIn (fun z => marked? z = true) (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) D) t := by
    rw [scopeRec_flat (laterUses?_sound hl)]
    have hc := constScope_frame (M := M) (ι := ι) (X := fun z => marked? z = true) (vals ρ) hρ
    exact FrameIn.append (d := t) hc.1 hc.2 (frameIn_of_framed hF hκF hκ') fun _ h _ => h
  rw [atomIn_unmark hm hxs hF' hE]
  rw [agreeOn?, Bool.and_eq_true, beq_iff_eq] at hag
  unfold semIn
  rw [scopeRec_flat (laterUses?_sound hl), scopeRec_flat (laterUses?_sound hl')]
  refine congrFun (den_agree _ fun z hz => ?_) s
  have := scopeOf_differ (M := M) D D' [] (κ ++ M.preludeScope) (κ ++ M.preludeScope) hag.1 (fun _ _ => rfl)
    z (clean?_sound hag.2 hz)
  simp only [List.lookup_append, this]

/-- ref's reading of a definition that is an instance's marked `ENABLED` is
what the definition means in the module as written. -/
theorem atomIn_eq_modSem {mods : List Module} {k : _root_.Nat} {m fm fm' : Module} {κ : Scope U}
    {Γ Θ : List _root_.String} {ι : _root_.String → U} {chk : Bool} (T : List _root_.String)
    (htw : twins? T mods (k + 1) m = true) (hκ : ValScope κ Γ Θ)
    (hfl : flattenParts (mods.map (twinNamed T mods)) m [] (k + 1) chk = .ok fm')
    {y : _root_.String} {a tup t : Expr} {xs : List (_root_.String × _root_.String)}
    (hok : flatOk? (mods.map (twinNamed T mods)) k m fm' fm'.defs Γ Θ (.name y) = true)
    (hd : (y, [], .op "ENABLED" [t]) ∈ fm'.defs) (hnd : (fm'.defs.map (·.1)).Nodup)
    (hl : laterUses? fm.defs = true) (hl' : laterUses? fm'.defs = true)
    (hag : agreeOn? fm.defs fm'.defs (.op "ENABLED" [t]) = true)
    (hm : enabledMarks (.op "$in" [a, tup, t]) = some (xs, t)) (hxs : ∀ p ∈ xs, marked? p.1 = true)
    (hF : framed? fm.defs t = true) (hκF : AllResp (fun z => marked? z = true) κ) (hκ' : κ.lookup "'" = none)
    (hE : (M.scopeRec (κ ++ M.preludeScope) fm.defs).lookup "ENABLED" = none) (s : Moment U) :
    atomIn M ι κ fm.defs [] (.op "ENABLED" [.op "$in" [a, tup, t]]) s =
      M.modSem mods (k + 1) m κ (.name y) s := by
  have h0 : M.constScope ι (vals []) = [] := by simp [vals, constScope]
  rw [atomIn_eq_twin (D' := fm'.defs) (by simp [vals]) hl hl' hag hm hxs hF hκF hκ' (by rw [h0]; exact hE),
    ← modSem_twin T mods (k + 1) m htw, modSem_flatOk hκ hfl hok]
  unfold semIn sem
  rw [h0, List.nil_append, scopeRec_flat (laterUses?_sound hl'), den_name_def hd (laterUses?_sound hl') hnd]

end Manyanlib.Ref.Spec.Model
