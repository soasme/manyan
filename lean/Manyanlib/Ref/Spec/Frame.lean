import Manyanlib.Ref.Spec.Induction

/-!
# What a prime hides

`e'` reads the next state alone: `den` of an expression that reads the
names `X` only under a prime is the same of two moments whose current
states differ only at `X` (`den_frame`). Specifying Systems §17.8's twin
of an instance's `ENABLED A` reads its fresh `x^j` only so
(`Expr.primesOut`), so ref may give them any current value
(`enabledAt`'s marks).
-/

namespace Manyanlib.Ref.Spec.Model

variable {U : Type _} {M : Model U}

/-- Two moments alike but for the current values of `X`. -/
def Same (X : _root_.String → Prop) (m m' : Moment U) : Prop :=
  m.nxt = m'.nxt ∧ m.primed = m'.primed ∧ ∀ y, ¬ X y → m.cur y = m'.cur y

/-- `e` is the same of moments alike but for `X`. -/
def RespE (X : _root_.String → Prop) (e : Exp U) : Prop :=
  ∀ m m' : Moment U, Same X m m' → e m = e m'

def RespArg (X : _root_.String → Prop) : Arg U → Prop
  | .exp e => RespE X e
  | .op f => ∀ es, (∀ e ∈ es, RespE X e) → RespE X (f es)

def RespMeaning (X : _root_.String → Prop) : Meaning U → Prop
  | .exp e => RespE X e
  | .op f => ∀ as, (∀ a ∈ as, RespArg X a) → RespE X (f as)

/-- Where `e` reads `x` now: as `Mentions`, but not in the argument of a
prime, nor `'` itself; a `LET`'s name is one. -/
inductive NowMentions (x : _root_.String) : Expr → Prop
  | name : NowMentions x (.name x)
  | op {args : List Expr} : x ≠ "'" → NowMentions x (.op x args)
  | arg {o : _root_.String} {args : List Expr} {a : Expr} : a ∈ args → NowMentions x a →
      ¬ (o = "'" ∧ args.length = 1) → NowMentions x (.op o args)
  | bindName {b y s body} : x = y → NowMentions x (.bind b y s body)
  | bindSet {b y s body} : NowMentions x s → NowMentions x (.bind b y s body)
  | bindBody {b y s body} : x ≠ y → NowMentions x body → NowMentions x (.bind b y s body)
  | select {y s body} : x = "SelectSeq" → NowMentions x (.bind .select y s body)
  | letName {y ps d body} : x = y → NowMentions x (.letIn y ps d body)
  | param {y ps d body} : x ∈ ps → NowMentions x (.letIn y ps d body)
  | letDef {y ps d body} : NowMentions x d → NowMentions x (.letIn y ps d body)
  | letBody {y ps d body} : x ≠ y → NowMentions x body → NowMentions x (.letIn y ps d body)
  | field {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → NowMentions x fe.2 → NowMentions x (.record fs)
  | fieldSet {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → NowMentions x fe.2 → NowMentions x (.recordSet fs)
  | exceptFcn {f us} : NowMentions x f → NowMentions x (.except f us)
  | exceptKey {f} {us : List (List Expr × Expr)} {q k} : q ∈ us → k ∈ q.1 → NowMentions x k →
      NowMentions x (.except f us)
  | exceptVal {f} {us : List (List Expr × Expr)} {q} : q ∈ us → NowMentions x q.2 → NowMentions x (.except f us)
  | guard {arms : List (Expr × Expr)} {other a} : a ∈ arms → NowMentions x a.1 → NowMentions x (.case arms other)
  | arm {arms : List (Expr × Expr)} {other a} : a ∈ arms → NowMentions x a.2 → NowMentions x (.case arms other)
  | other {arms o} : NowMentions x o → NowMentions x (.case arms (some o))
  | lamParam {ps e} : x ∈ ps → NowMentions x (.lambda ps e)
  | lamBody {ps e} : NowMentions x e → NowMentions x (.lambda ps e)

/-- `ρ` leaves `'` its meaning and `e` binds no `'`; each name `e` reads
now means in `ρ` what `RespMeaning` says, and one `ρ` does not bind is
not of `X`. -/
def FrameIn (X : _root_.String → Prop) (ρ : Scope U) (e : Expr) : Prop :=
  ρ.lookup "'" = none ∧ ¬ NowMentions "'" e ∧
    ∀ x, NowMentions x e → (ρ.lookup x = none → ¬ X x) ∧ ∀ v, ρ.lookup x = some v → RespMeaning X v

theorem respE_const {X : _root_.String → Prop} (u : U) : RespE X fun (_ : Moment U) => u := fun _ _ _ => rfl

theorem FrameIn.append {X : _root_.String → Prop} {L ρ : Scope U} {e d : Expr}
    (hL : ∀ x v, L.lookup x = some v → RespMeaning X v) (hL' : L.lookup "'" = none)
    (h : FrameIn X ρ e) (hm : ∀ x, NowMentions x d → L.lookup x = none → NowMentions x e) : FrameIn X (L ++ ρ) d := by
  refine ⟨by rw [List.lookup_append, hL']; exact h.1, fun hp => h.2.1 (hm _ hp hL'), fun x hx => ?_⟩
  rw [List.lookup_append]
  cases hl : L.lookup x with
  | some v => exact ⟨by simp, fun w hw => by simp at hw; subst hw; exact hL x v hl⟩
  | none => simpa using h.2.2 x (hm x hx hl)

theorem FrameIn.cons {X : _root_.String → Prop} {ρ : Scope U} {e d : Expr} {y : _root_.String} {v : Meaning U}
    (hv : RespMeaning X v) (hy : y ≠ "'") (h : FrameIn X ρ e) (hm : ∀ x, NowMentions x d → x ≠ y → NowMentions x e) :
    FrameIn X ((y, v) :: ρ) d :=
  FrameIn.append (L := [(y, v)]) (fun x w hw => by
      simp only [List.lookup] at hw; split at hw <;> first | (cases hw; exact hv) | cases hw)
    (by simp only [List.lookup, show ("'" == y) = false by simp [Ne.symm hy]]) h fun x hx hl => hm x hx fun e => by subst e; simp [List.lookup] at hl

theorem respArg_toExp {X : _root_.String → Prop} {a : Arg U} (h : RespArg X a) : RespE X (Arg.toExp M a) := by
  cases a with
  | exp e => exact h
  | op f => exact respE_const _

theorem bindParams_frame {X : _root_.String → Prop} {ps : List _root_.String} {as : List (Arg U)}
    (ha : ∀ a ∈ as, RespArg X a) : ∀ x v, (M.bindParams ps as).lookup x = some v → RespMeaning X v := fun x v hv => by
  have hm := List.of_mem_zip (lookup_mem hv)
  obtain ⟨a, ha', e⟩ := List.mem_map.1 hm.2
  have hsa : RespArg X a := by
    rcases List.mem_append.1 ha' with ha' | ha'
    · exact ha a ha'
    · rw [List.eq_of_mem_replicate ha']; exact respE_const _
  subst e
  cases a with
  | exp e => exact hsa
  | op f =>
    intro bs hb
    refine hsa _ fun e he => ?_
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 he
    exact respArg_toExp (hb b hb')

theorem bindParams_prime {ps : List _root_.String} {as : List (Arg U)} (h : "'" ∉ ps) :
    (M.bindParams ps as).lookup "'" = none := by
  cases hl : (M.bindParams ps as).lookup "'" with
  | none => rfl
  | some v => exact absurd (List.of_mem_zip (lookup_mem hl)).1 h

/-- A prime is the same of moments alike but for current values. -/
theorem prime_frame {X : _root_.String → Prop} (a : Exp U) : RespE X (M.prime a) := fun m m' ⟨hn, hp, _⟩ => by
  unfold prime
  rw [hp]
  split
  · rfl
  · congr 1
    cases m; cases m'; simp only at hn hp ⊢; rw [hn]

theorem prim_frame {X : _root_.String → Prop} {o : _root_.String} {es : List (Exp U)} (he : ∀ e ∈ es, RespE X e) :
    RespE X (M.prim o es) := fun m m' hs => by
  have hmap : es.map (· m) = es.map (· m') := List.map_congr_left fun e h => he e h m m' hs
  unfold prim
  split
  · exact prime_frame _ m m' hs
  · rename_i a; simp only
    rw [prime_frame a m m' hs, he a (.head _) m m' hs]
  · rename_i a v; simp only
    rw [prime_frame v m m' hs, he a (.head _) m m' hs, he v (.tail _ (.head _)) m m' hs]
  · rename_i a v; simp only
    rw [prime_frame v m m' hs, he a (.head _) m m' hs, he v (.tail _ (.head _)) m m' hs]
  · rename_i a; simp only
    obtain ⟨_, _, hc⟩ := hs
    congr 1
    refine propext (exists_congr fun t => ?_)
    rw [he a (.head _) { cur := m.cur, nxt := t } { cur := m'.cur, nxt := t } ⟨rfl, rfl, hc⟩]
  · rename_i a b; simp only
    obtain ⟨hn, _, hc⟩ := hs
    congr 1
    refine propext (exists_congr fun t => ?_)
    rw [he a (.head _) { cur := m.cur, nxt := t } { cur := m'.cur, nxt := t } ⟨rfl, rfl, hc⟩, hn]
  · simp only; rw [hmap]

theorem denArgs_frame {X : _root_.String → Prop} {ρ : Scope U} : ∀ {args : List Expr}, (∀ a ∈ args, RespE X (M.den ρ a)) →
    (∀ g, .name g ∈ args → ∀ f, ρ.lookup g = some (.op f) → RespMeaning X (.op f)) →
    (∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U), (∀ e ∈ es, RespE X e) →
      RespE X (M.den (M.bindParams ps (es.map .exp) ++ ρ) b)) →
    ∀ a ∈ M.denArgs ρ args, RespArg X a
  | [], _, _, _ => by rw [denArgs]; nofun
  | a :: args, hd, hl, hb => by
    have ih := denArgs_frame (args := args) (fun b hb => hd b (.tail _ hb))
      (fun g hg => hl g (.tail _ hg)) (fun ps b hm => hb ps b (.tail _ hm))
    intro x hx
    cases a with
    | lambda ps b =>
      simp only [denArgs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hb ps b (.head _)
      · exact ih x hx
    | name g =>
      cases hg : ρ.lookup g with
      | some v => cases v with
        | op f =>
          simp only [denArgs, hg, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact fun es he => hl g (.head _) f hg _ fun a ha => by
              obtain ⟨e, he', rfl⟩ := List.mem_map.1 ha; exact he e he'
          · exact ih x hx
        | exp _ =>
          simp only [denArgs, hg, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hd _ (.head _)
          · exact ih x hx
      | none =>
        simp only [denArgs, hg, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hd _ (.head _)
        · exact ih x hx
    | _ =>
      simp only [denArgs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hd _ (.head _)
      · exact ih x hx

theorem FrameIn.sub {X : _root_.String → Prop} {ρ : Scope U} {e d : Expr} (h : FrameIn X ρ e)
    (hm : ∀ x, NowMentions x d → NowMentions x e) : FrameIn X ρ d :=
  ⟨h.1, fun hp => h.2.1 (hm _ hp), fun x hx => h.2.2 x (hm x hx)⟩

theorem FrameIn.ne {X : _root_.String → Prop} {ρ : Scope U} {e : Expr} {x : _root_.String} (h : FrameIn X ρ e)
    (hx : NowMentions x e) : x ≠ "'" := fun hq => h.2.1 (hq ▸ hx)

/-- An expression that reads `X` only under a prime, in a scope whose
meanings it reads are the same of moments alike but for `X`, is. -/
theorem den_frame {X : _root_.String → Prop} : ∀ (e : Expr) {ρ : Scope U}, FrameIn X ρ e → RespE X (M.den ρ e)
  | .bool _, _, _ | .int _, _, _ | .str _, _, _ => fun _ _ _ => rfl
  | .lambda .., _, _ => by rw [den]; exact respE_const _
  | .name x, ρ, h => by
    rw [den]
    cases hl : ρ.lookup x with
    | none =>
      have hX := (h.2.2 x .name).1 hl
      exact fun m m' hc => by
        show M.free x m = M.free x m'; unfold free; split <;> first | rfl | exact hc.2.2 x hX
    | some v => cases v with
      | exp e => exact (h.2.2 x .name).2 _ hl
      | op f => exact respE_const _
  | .op o args, ρ, h => by
    rw [den]
    cases hl : ρ.lookup o with
    | none =>
      rw [denList_eq]
      by_cases hp : o = "'" ∧ args.length = 1
      · obtain ⟨rfl, hlen⟩ := hp
        obtain ⟨a, rfl⟩ : ∃ a, args = [a] := List.length_eq_one_iff.1 hlen
        show RespE X (M.prim "'" [M.den ρ a])
        unfold prim; exact prime_frame _
      · exact prim_frame fun e he => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
          have := List.sizeOf_lt_of_mem ha
          exact den_frame a (h.sub fun x hx => .arg ha hx hp)
    | some v =>
      have ho : o ≠ "'" := fun e => by subst e; rw [h.1] at hl; cases hl
      have hp : ¬ (o = "'" ∧ args.length = 1) := fun hp => ho hp.1
      have hd : ∀ e ∈ args, RespE X (M.den ρ e) := fun e he =>
        have := List.sizeOf_lt_of_mem he
        den_frame e (h.sub fun x hx => .arg he hx hp)
      cases v with
      | exp e =>
        simp only
        split
        · exact (h.2.2 o (.op ho)).2 _ hl
        · exact respE_const _
      | op f =>
        refine ((h.2.2 o (.op ho)).2 _ hl) _ (denArgs_frame hd
          (fun g hg f hf => (h.2.2 g (.arg hg .name hp)).2 _ hf) fun ps b hm es he => ?_)
        have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
        have := List.sizeOf_lt_of_mem hm
        exact den_frame b (FrameIn.append (bindParams_frame fun a ha => by
            obtain ⟨e, he', rfl⟩ := List.mem_map.1 ha; exact he e he')
          (bindParams_prime fun hq => h.2.1 (.arg hm (.lamParam hq) hp)) h
          fun x hx _ => .arg hm (.lamBody hx) hp)
  | .bind b y s body, ρ, h => by
    have hy : y ≠ "'" := h.ne (.bindName rfl)
    have hS := den_frame s (h.sub fun x hx => .bindSet hx)
    have hB : ∀ u, RespE X (M.den ((y, .exp fun _ => u) :: ρ) body) := fun u =>
      den_frame body (FrameIn.cons (respE_const u) hy h fun x hx hne => .bindBody hne hx)
    have hR : ∀ F u, RespE X (M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body) := fun F u =>
      den_frame body (FrameIn.append (L := [(y, .exp fun _ => u), ("$self", .exp fun _ => F)])
        (fun x v hv => by
          simp only [List.lookup] at hv
          split at hv
          · cases hv; exact respE_const u
          · split at hv
            · cases hv; exact respE_const F
            · cases hv)
        (by simp only [List.lookup, show ("'" == y) = false by simp [Ne.symm hy],
              show ("'" == "$self") = false by decide])
        h fun x hx hl => .bindBody (fun e => by subst e; simp [List.lookup] at hl) hx)
    intro m m' hc
    cases b
    case select =>
      rw [den]
      cases hl : ρ.lookup "SelectSeq" with
      | some v => cases v with
        | op f =>
          simp only
          refine ((h.2.2 _ (.select rfl)).2 _ hl) _ (fun a ha => ?_) m m' hc
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl
          · exact hS
          · intro es he n n' hn
            have e1 : (es.headD fun _ => M.default) n = (es.headD fun _ => M.default) n' := by
              cases es with
              | nil => rfl
              | cons e _ => exact he e (.head _) n n' hn
            simp only
            rw [e1]; exact hB _ n n' hn
        | exp _ => rfl
      | none => rfl
    all_goals
      by_cases hs : s = .name "$any"
      · subst hs
        rw [den]
        simp only [hS m m' hc, fun u => hB u m m' hc, fun F u => hR F u m m' hc]
      · rw [den] <;> first | exact hs | simp only [hS m m' hc, fun u => hB u m m' hc, fun F u => hR F u m m' hc]
  | .record fs, ρ, h => fun m m' hc => by
    have hF : fs.map (fun fe => M.den ρ fe.2 m) = fs.map (fun fe => M.den ρ fe.2 m') :=
      List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        den_frame fe.2 (h.sub fun x hx => .field hfe hx) m m' hc
    rw [den]; simp only [denFields_eq, List.map_map, Function.comp_def, hF]
  | .recordSet fs, ρ, h => fun m m' hc => by
    have hF : fs.map (fun fe => M.den ρ fe.2 m) = fs.map (fun fe => M.den ρ fe.2 m') :=
      List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        den_frame fe.2 (h.sub fun x hx => .fieldSet hfe hx) m m' hc
    rw [den]; simp only [denFields_eq, List.map_map, Function.comp_def, hF]
  | .except f us, ρ, h => fun m m' hc => by
    have hf := den_frame f (h.sub fun x hx => .exceptFcn hx) m m' hc
    have hu : ∀ q ∈ us, (q.1.map fun k => M.den ρ k m) = (q.1.map fun k => M.den ρ k m') ∧
        ∀ old, M.den (("@", .exp fun _ => old) :: ρ) q.2 m = M.den (("@", .exp fun _ => old) :: ρ) q.2 m' :=
      fun q hq =>
        have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
        have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
        have h3 := List.sizeOf_lt_of_mem hq
        ⟨List.map_congr_left fun k hk =>
          have h4 := List.sizeOf_lt_of_mem hk
          den_frame k (h.sub fun x hx => .exceptKey hq hk hx) m m' hc,
         fun old => den_frame q.2 (FrameIn.cons (v := .exp fun _ => old) (respE_const old) (by decide) h
           fun x hx _ => .exceptVal hq hx) m m' hc⟩
    rw [den]
    simp only [denUpdates_eq, List.foldl_map, List.map_map, Function.comp_def, hf]
    refine foldl_congr_mem _ _ fun q hq v => ?_
    simp only [(hu q hq).1, (hu q hq).2]
  | .letIn y ps d body, ρ, h => by
    have hy : y ≠ "'" := h.ne (.letName rfl)
    rw [den]
    split
    · exact den_frame body (FrameIn.cons (den_frame d (h.sub fun x hx => .letDef hx)) hy h
        fun x hx hne => .letBody hne hx)
    · refine den_frame body (FrameIn.cons (fun as ha => ?_) hy h fun x hx hne => .letBody hne hx)
      exact den_frame d (FrameIn.append (bindParams_frame ha)
        (bindParams_prime fun hq => h.2.1 (.param hq)) h fun x hx _ => .letDef hx)
  | .case arms other, ρ, h => fun m m' hc => by
    have hA : ∀ a ∈ arms, M.den ρ a.1 m = M.den ρ a.1 m' ∧ M.den ρ a.2 m = M.den ρ a.2 m' := fun a ha =>
      have h1 : sizeOf a.1 < sizeOf a := by cases a; simp; omega
      have h2 : sizeOf a.2 < sizeOf a := by cases a; simp; omega
      have := List.sizeOf_lt_of_mem ha
      ⟨den_frame a.1 (h.sub fun x hx => .guard ha hx) m m' hc, den_frame a.2 (h.sub fun x hx => .arm ha hx) m m' hc⟩
    have e1 : arms.map (fun a => M.den ρ a.1 m) = arms.map (fun a => M.den ρ a.1 m') :=
      List.map_congr_left fun a ha => (hA a ha).1
    have e2 : arms.map (fun a => M.den ρ a.2 m) = arms.map (fun a => M.den ρ a.2 m') :=
      List.map_congr_left fun a ha => (hA a ha).2
    cases other with
    | none => rw [den]; simp only [denArms_eq, List.map_map, Function.comp_def, e1, e2]
    | some o =>
      have := den_frame o (h.sub fun x hx => .other hx) m m' hc
      rw [den]; simp only [denArms_eq, List.map_map, Function.comp_def, e1, e2, this]
termination_by e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

/-- `UNCHANGED v`, `[A]_v` or `<<A>>_v` outside a prime, whatever the
names bound around it: what `Expr.primedTo` primes of its own. -/
inductive SugarNow : Expr → Prop
  | unchanged {a} : SugarNow (.op "UNCHANGED" [a])
  | box {a v} : SugarNow (.op "[A]_" [a, v])
  | angle {a v} : SugarNow (.op "<<A>>_" [a, v])
  | arg {o : _root_.String} {args : List Expr} {a : Expr} : a ∈ args → SugarNow a →
      ¬ (o = "'" ∧ args.length = 1) → SugarNow (.op o args)
  | bindSet {b y s body} : SugarNow s → SugarNow (.bind b y s body)
  | bindBody {b y s body} : SugarNow body → SugarNow (.bind b y s body)
  | lamBody {ps e} : SugarNow e → SugarNow (.lambda ps e)
  | letDef {y ps d body} : SugarNow d → SugarNow (.letIn y ps d body)
  | letBody {y ps d body} : SugarNow body → SugarNow (.letIn y ps d body)
  | field {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → SugarNow fe.2 → SugarNow (.record fs)
  | fieldSet {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → SugarNow fe.2 → SugarNow (.recordSet fs)
  | exceptFcn {f us} : SugarNow f → SugarNow (.except f us)
  | exceptKey {f} {us : List (List Expr × Expr)} {q k} : q ∈ us → k ∈ q.1 → SugarNow k → SugarNow (.except f us)
  | exceptVal {f} {us : List (List Expr × Expr)} {q} : q ∈ us → SugarNow q.2 → SugarNow (.except f us)
  | guard {arms : List (Expr × Expr)} {other a} : a ∈ arms → SugarNow a.1 → SugarNow (.case arms other)
  | arm {arms : List (Expr × Expr)} {other a} : a ∈ arms → SugarNow a.2 → SugarNow (.case arms other)
  | other {arms o} : SugarNow o → SugarNow (.case arms (some o))

theorem primedTo_op {xs : List _root_.String} {j o : _root_.String} {args : List Expr}
    (h1 : ¬ (o = "'" ∧ args.length = 1)) (h2 : ¬ SugarNow (.op o args)) :
    (Expr.op o args).primedTo xs j false = .op o (args.map (·.primedTo xs j false)) := by
  have u : ∀ a, SugarNow (.op "UNCHANGED" [a]) := fun _ => .unchanged
  have b : ∀ a v, SugarNow (.op "[A]_" [a, v]) := fun _ _ => .box
  have g : ∀ a v, SugarNow (.op "<<A>>_" [a, v]) := fun _ _ => .angle
  rw [Expr.primedTo.eq_def]
  split <;> simp_all [List.map_attach_eq_pmap]

/-- `primedTo`, out of primes, renames nothing a sugar-free expression
reads now: what it reads now, the expression does. -/
theorem nowMentions_primedTo {xs : List _root_.String} {j z : _root_.String} :
    ∀ (e : Expr), ¬ SugarNow e → NowMentions z (e.primedTo xs j false) → NowMentions z e
  | .name x, _, h => by simpa [Expr.primedTo] using h
  | .op o args, hs, h => by
    by_cases hp : o = "'" ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := hp
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
      rw [Expr.primedTo] at h
      cases h with
      | op hq => exact absurd rfl hq
      | arg _ _ hp => exact absurd ⟨rfl, by simp⟩ hp
    · rw [primedTo_op hp hs] at h
      cases h with
      | op hq => exact .op hq
      | arg ha hz hp' =>
        obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
        have hp'' : ¬ (o = "'" ∧ args.length = 1) := hp
        exact .arg ha' (nowMentions_primedTo a (fun k => hs (.arg ha' k hp'')) hz) hp''
  | .bind b y s body, hs, h => by
    rw [Expr.primedTo] at h
    cases h with
    | bindName e => exact .bindName e
    | bindSet hz => exact .bindSet (nowMentions_primedTo s (fun k => hs (.bindSet k)) hz)
    | bindBody hne hz => exact .bindBody hne (nowMentions_primedTo body (fun k => hs (.bindBody k)) hz)
    | select e => exact .select e
  | .lambda ps body, hs, h => by
    rw [Expr.primedTo] at h
    cases h with
    | lamParam hp => exact .lamParam hp
    | lamBody hz => exact .lamBody (nowMentions_primedTo body (fun k => hs (.lamBody k)) hz)
  | .record fs, hs, h => by
    rw [Expr.primedTo] at h
    cases h with
    | field hf hz =>
      obtain ⟨⟨fe, hfe⟩, _, rfl⟩ := List.mem_map.1 hf
      exact .field hfe (nowMentions_primedTo fe.2 (fun k => hs (.field hfe k)) hz)
  | .recordSet fs, hs, h => by
    rw [Expr.primedTo] at h
    cases h with
    | fieldSet hf hz =>
      obtain ⟨⟨fe, hfe⟩, _, rfl⟩ := List.mem_map.1 hf
      exact .fieldSet hfe (nowMentions_primedTo fe.2 (fun k => hs (.fieldSet hfe k)) hz)
  | .except f us, hs, h => by
    rw [Expr.primedTo] at h
    cases h with
    | exceptFcn hz => exact .exceptFcn (nowMentions_primedTo f (fun k => hs (.exceptFcn k)) hz)
    | exceptKey hq hk hz =>
      obtain ⟨⟨q, hq'⟩, _, rfl⟩ := List.mem_map.1 hq
      obtain ⟨⟨k, hk'⟩, _, rfl⟩ := List.mem_map.1 hk
      exact .exceptKey hq' hk' (nowMentions_primedTo k (fun k' => hs (.exceptKey hq' hk' k')) hz)
    | exceptVal hq hz =>
      obtain ⟨⟨q, hq'⟩, _, rfl⟩ := List.mem_map.1 hq
      exact .exceptVal hq' (nowMentions_primedTo q.2 (fun k => hs (.exceptVal hq' k)) hz)
  | .letIn y ps d body, hs, h => by
    rw [Expr.primedTo] at h
    cases h with
    | letName e => exact .letName e
    | param hp => exact .param hp
    | letDef hz => exact .letDef (nowMentions_primedTo d (fun k => hs (.letDef k)) hz)
    | letBody hne hz => exact .letBody hne (nowMentions_primedTo body (fun k => hs (.letBody k)) hz)
  | .case arms none, hs, h => by
    rw [Expr.primedTo] at h
    cases h with
    | guard ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact .guard ha' (nowMentions_primedTo a.1 (fun k => hs (.guard ha' k)) hz)
    | arm ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact .arm ha' (nowMentions_primedTo a.2 (fun k => hs (.arm ha' k)) hz)
  | .case arms (some o), hs, h => by
    rw [Expr.primedTo] at h
    cases h with
    | guard ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact .guard ha' (nowMentions_primedTo a.1 (fun k => hs (.guard ha' k)) hz)
    | arm ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact .arm ha' (nowMentions_primedTo a.2 (fun k => hs (.arm ha' k)) hz)
    | other hz => exact .other (nowMentions_primedTo o (fun k => hs (.other k)) hz)
  | .bool _, _, h | .int _, _, h | .str _, _, h => by simpa [Expr.primedTo] using h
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

theorem sugar_op {o : _root_.String} {args : List Expr} (h : SugarNow (.op o args)) :
    (o = "UNCHANGED" ∧ args.length = 1) ∨ (o = "[A]_" ∧ args.length = 2) ∨ (o = "<<A>>_" ∧ args.length = 2) ∨
    ∃ a ∈ args, SugarNow a ∧ ¬ (o = "'" ∧ args.length = 1) := by
  cases h with
  | unchanged => exact .inl ⟨rfl, rfl⟩
  | box => exact .inr (.inl ⟨rfl, rfl⟩)
  | angle => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | arg ha hz hp => exact .inr (.inr (.inr ⟨_, ha, hz, hp⟩))

/-- An operator `primesOut` writes, of arguments none of which is sugar,
is none. -/
theorem sugar_write {o : _root_.String} {args : List Expr} (ho : o ≠ "UNCHANGED" ∧ o ≠ "[A]_" ∧ o ≠ "<<A>>_")
    (h : ∀ a ∈ args, ¬ SugarNow a) : ¬ SugarNow (.op o args) := fun hs => by
  rcases sugar_op hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨a, ha, hz, _⟩
  · exact ho.1 rfl
  · exact ho.2.1 rfl
  · exact ho.2.2 rfl
  · exact h a ha hz

theorem not_sugar_prime {a : Expr} : ¬ SugarNow (.op "'" [a]) := fun hs => by
  rcases sugar_op hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hp⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact hp ⟨rfl, rfl⟩

/-- `primesOut` leaves no `UNCHANGED v`, `[A]_v` or `<<A>>_v` out of a prime. -/
theorem primesOut_sugar : ∀ e : Expr, ¬ SugarNow e.primesOut
  | .op o args => by
    by_cases hu : ∃ a, args = [a] ∧ o = "UNCHANGED"
    · obtain ⟨a, rfl, rfl⟩ := hu
      rw [Expr.primesOut]
      refine sugar_write (by decide) fun x hx => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact not_sugar_prime
      · exact primesOut_sugar a
    by_cases hb : ∃ a v, args = [a, v] ∧ o = "[A]_"
    · obtain ⟨a, v, rfl, rfl⟩ := hb
      rw [Expr.primesOut]
      refine sugar_write (by decide) fun x hx => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact primesOut_sugar a
      · refine sugar_write (by decide) fun y hy => ?_
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl
        · exact not_sugar_prime
        · exact primesOut_sugar v
    by_cases hg : ∃ a v, args = [a, v] ∧ o = "<<A>>_"
    · obtain ⟨a, v, rfl, rfl⟩ := hg
      rw [Expr.primesOut]
      refine sugar_write (by decide) fun x hx => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact primesOut_sugar a
      · refine sugar_write (by decide) fun y hy => ?_
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl
        refine sugar_write (by decide) fun w hw => ?_
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
        rcases hw with rfl | rfl
        · exact not_sugar_prime
        · exact primesOut_sugar v
    have e : (Expr.op o args).primesOut = .op o (args.map Expr.primesOut) := by
      rw [Expr.primesOut.eq_def]
      split <;> simp_all [List.map_attach_eq_pmap]
    rw [e]; intro h
    rcases sugar_op h with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨x, hx, hz, _⟩
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (by simpa using hl)
      exact hu ⟨a, ha, rfl⟩
    · rcases args with _ | ⟨a, _ | ⟨v, _ | _⟩⟩ <;> simp at hl
      exact hb ⟨a, v, rfl, rfl⟩
    · rcases args with _ | ⟨a, _ | ⟨v, _ | _⟩⟩ <;> simp at hl
      exact hg ⟨a, v, rfl, rfl⟩
    · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hx
      have := List.sizeOf_lt_of_mem ha'
      exact primesOut_sugar a hz
  | .bind b y s body => by
    rw [Expr.primesOut]; intro h
    cases h with
    | bindSet hz => exact primesOut_sugar s hz
    | bindBody hz => exact primesOut_sugar body hz
  | .lambda ps body => by
    rw [Expr.primesOut]; intro h
    cases h with
    | lamBody hz => exact primesOut_sugar body hz
  | .record fs => by
    rw [Expr.primesOut]; intro h
    cases h with
    | field hf hz =>
      obtain ⟨⟨fe, hfe⟩, _, rfl⟩ := List.mem_map.1 hf
      exact primesOut_sugar fe.2 hz
  | .recordSet fs => by
    rw [Expr.primesOut]; intro h
    cases h with
    | fieldSet hf hz =>
      obtain ⟨⟨fe, hfe⟩, _, rfl⟩ := List.mem_map.1 hf
      exact primesOut_sugar fe.2 hz
  | .except f us => by
    rw [Expr.primesOut]; intro h
    cases h with
    | exceptFcn hz => exact primesOut_sugar f hz
    | exceptKey hq hk hz =>
      obtain ⟨⟨q, hq'⟩, _, rfl⟩ := List.mem_map.1 hq
      obtain ⟨⟨k, hk'⟩, _, rfl⟩ := List.mem_map.1 hk
      exact primesOut_sugar k hz
    | exceptVal hq hz =>
      obtain ⟨⟨q, hq'⟩, _, rfl⟩ := List.mem_map.1 hq
      exact primesOut_sugar q.2 hz
  | .letIn y ps d body => by
    rw [Expr.primesOut]; intro h
    cases h with
    | letDef hz => exact primesOut_sugar d hz
    | letBody hz => exact primesOut_sugar body hz
  | .case arms none => by
    rw [Expr.primesOut]; intro h
    cases h with
    | guard ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact primesOut_sugar a.1 hz
    | arm ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact primesOut_sugar a.2 hz
  | .case arms (some o) => by
    rw [Expr.primesOut]; intro h
    cases h with
    | guard ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact primesOut_sugar a.1 hz
    | arm ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact primesOut_sugar a.2 hz
    | other hz => exact primesOut_sugar o hz
  | .name _ | .bool _ | .int _ | .str _ => by unfold Expr.primesOut; intro h; cases h
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (simp; omega)
    | (subst_vars; simp; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›; cases q;
       simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

/-- The operators `primesOut` writes. -/
def outOps : List _root_.String := ["=", "\\/", "/\\", "~"]

theorem nowMentions_prime_arg {z : _root_.String} {a : Expr} (h : NowMentions z (.op "'" [a])) : False := by
  cases h with
  | op hq => exact hq rfl
  | arg _ _ hp => exact hp ⟨rfl, rfl⟩

/-- `primesOut` reads now what `e` does, and the operators it writes. -/
theorem nowMentions_primesOut {z : _root_.String} :
    ∀ e : Expr, NowMentions z e.primesOut → NowMentions z e ∨ z ∈ outOps
  | .op o args, h => by
    have keep : ∀ a ∈ args, ¬ (o = "'" ∧ args.length = 1) → NowMentions z a → NowMentions z (.op o args) :=
      fun a ha hp hz => .arg ha hz hp
    by_cases hu : ∃ a, args = [a] ∧ o = "UNCHANGED"
    · obtain ⟨a, rfl, rfl⟩ := hu
      rw [Expr.primesOut] at h
      cases h with
      | op _ => exact .inr (by simp [outOps])
      | arg ha hz _ =>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact (nowMentions_prime_arg hz).elim
        · exact (nowMentions_primesOut a hz).imp (keep a (.head _) (fun hq => absurd hq.1 (by decide))) id
    by_cases hb : ∃ a v, args = [a, v] ∧ o = "[A]_"
    · obtain ⟨a, v, rfl, rfl⟩ := hb
      rw [Expr.primesOut] at h
      cases h with
      | op _ => exact .inr (by simp [outOps])
      | arg ha hz _ =>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact (nowMentions_primesOut a hz).imp (keep a (.head _) (fun hq => absurd hq.1 (by decide))) id
        · cases hz with
          | op _ => exact .inr (by simp [outOps])
          | arg ha hz _ =>
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl
            · exact (nowMentions_prime_arg hz).elim
            · exact (nowMentions_primesOut v hz).imp (keep v (.tail _ (.head _)) (fun hq => absurd hq.1 (by decide))) id
    by_cases hg : ∃ a v, args = [a, v] ∧ o = "<<A>>_"
    · obtain ⟨a, v, rfl, rfl⟩ := hg
      rw [Expr.primesOut] at h
      cases h with
      | op _ => exact .inr (by simp [outOps])
      | arg ha hz _ =>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact (nowMentions_primesOut a hz).imp (keep a (.head _) (fun hq => absurd hq.1 (by decide))) id
        · cases hz with
          | op _ => exact .inr (by simp [outOps])
          | arg ha hz _ =>
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl
            cases hz with
            | op _ => exact .inr (by simp [outOps])
            | arg ha hz _ =>
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
              rcases ha with rfl | rfl
              · exact (nowMentions_prime_arg hz).elim
              · exact (nowMentions_primesOut v hz).imp (keep v (.tail _ (.head _)) (fun hq => absurd hq.1 (by decide))) id
    have e : (Expr.op o args).primesOut = .op o (args.map Expr.primesOut) := by
      rw [Expr.primesOut.eq_def]
      split <;> simp_all [List.map_attach_eq_pmap]
    rw [e] at h
    cases h with
    | op hq => exact .inl (.op hq)
    | arg ha hz hp =>
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      have := List.sizeOf_lt_of_mem ha'
      exact (nowMentions_primesOut a hz).imp (keep a ha' (by simpa using hp)) id
  | .bind b y s body, h => by
    rw [Expr.primesOut] at h
    cases h with
    | bindName e => exact .inl (.bindName e)
    | bindSet hz => exact (nowMentions_primesOut s hz).imp .bindSet id
    | bindBody hne hz => exact (nowMentions_primesOut body hz).imp (.bindBody hne) id
    | select e => exact .inl (.select e)
  | .lambda ps body, h => by
    rw [Expr.primesOut] at h
    cases h with
    | lamParam hp => exact .inl (.lamParam hp)
    | lamBody hz => exact (nowMentions_primesOut body hz).imp .lamBody id
  | .record fs, h => by
    rw [Expr.primesOut] at h
    cases h with
    | field hf hz =>
      obtain ⟨⟨fe, hfe⟩, _, rfl⟩ := List.mem_map.1 hf
      exact (nowMentions_primesOut fe.2 hz).imp (.field hfe) id
  | .recordSet fs, h => by
    rw [Expr.primesOut] at h
    cases h with
    | fieldSet hf hz =>
      obtain ⟨⟨fe, hfe⟩, _, rfl⟩ := List.mem_map.1 hf
      exact (nowMentions_primesOut fe.2 hz).imp (.fieldSet hfe) id
  | .except f us, h => by
    rw [Expr.primesOut] at h
    cases h with
    | exceptFcn hz => exact (nowMentions_primesOut f hz).imp .exceptFcn id
    | exceptKey hq hk hz =>
      obtain ⟨⟨q, hq'⟩, _, rfl⟩ := List.mem_map.1 hq
      obtain ⟨⟨k, hk'⟩, _, rfl⟩ := List.mem_map.1 hk
      exact (nowMentions_primesOut k hz).imp (.exceptKey hq' hk') id
    | exceptVal hq hz =>
      obtain ⟨⟨q, hq'⟩, _, rfl⟩ := List.mem_map.1 hq
      exact (nowMentions_primesOut q.2 hz).imp (.exceptVal hq') id
  | .letIn y ps d body, h => by
    rw [Expr.primesOut] at h
    cases h with
    | letName e => exact .inl (.letName e)
    | param hp => exact .inl (.param hp)
    | letDef hz => exact (nowMentions_primesOut d hz).imp .letDef id
    | letBody hne hz => exact (nowMentions_primesOut body hz).imp (.letBody hne) id
  | .case arms none, h => by
    rw [Expr.primesOut] at h
    cases h with
    | guard ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact (nowMentions_primesOut a.1 hz).imp (.guard ha') id
    | arm ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact (nowMentions_primesOut a.2 hz).imp (.arm ha') id
  | .case arms (some o), h => by
    rw [Expr.primesOut] at h
    cases h with
    | guard ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact (nowMentions_primesOut a.1 hz).imp (.guard ha') id
    | arm ha hz =>
      obtain ⟨⟨a, ha'⟩, _, rfl⟩ := List.mem_map.1 ha
      exact (nowMentions_primesOut a.2 hz).imp (.arm ha') id
    | other hz => exact (nowMentions_primesOut o hz).imp .other id
  | .name _, h | .bool _, h | .int _, h | .str _, h => by unfold Expr.primesOut at h; exact .inl h
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (simp; omega)
    | (subst_vars; simp; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›; cases q;
       simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

/-- What an `ENABLED A`'s twin reads now: what `A` does, and the
operators `primesOut` writes; never a renamed `x^j` that `A` does not. -/
theorem twin_reads {xs : List _root_.String} {j z : _root_.String} (A : Expr)
    (h : NowMentions z (A.primesOut.primedTo xs j false)) : NowMentions z A ∨ z ∈ outOps :=
  nowMentions_primesOut A (nowMentions_primedTo _ (primesOut_sugar A) h)

/-- A name `e` reads now is among its names, bound or not. -/
theorem nowMentions_namesIn {z : _root_.String} {e : Expr} (h : NowMentions z e) : z ∈ namesIn e := by
  induction h with
  | name => rw [namesIn]; simp
  | op _ => rw [namesIn]; simp
  | @arg o args a ha _ _ ih =>
    rw [namesIn]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, List.mem_attach _ _, ih⟩)
  | bindName e => rw [namesIn]; simp [e]
  | bindSet _ ih => rw [namesIn]; simp [ih]
  | bindBody _ _ ih => rw [namesIn]; simp [ih]
  | select e => rw [namesIn]; simp [e]
  | letName e => rw [namesIn]; simp [e]
  | param hp => rw [namesIn]; simp [hp]
  | letDef _ ih => rw [namesIn]; simp [ih]
  | letBody _ _ ih => rw [namesIn]; simp [ih]
  | @field fs fe hf _ ih => rw [namesIn]; exact List.mem_flatMap.2 ⟨⟨fe, hf⟩, List.mem_attach _ _, ih⟩
  | @fieldSet fs fe hf _ ih => rw [namesIn]; exact List.mem_flatMap.2 ⟨⟨fe, hf⟩, List.mem_attach _ _, ih⟩
  | exceptFcn _ ih => rw [namesIn]; exact List.mem_append_left _ ih
  | @exceptKey f us q k hq hk _ ih =>
    rw [namesIn]; refine List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨q, hq⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨k, hk⟩, List.mem_attach _ _, ih⟩)
  | @exceptVal f us q hq _ ih =>
    rw [namesIn]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨q, hq⟩, List.mem_attach _ _, List.mem_append_right _ ih⟩)
  | @guard arms other a ha _ ih =>
    cases other <;> (rw [namesIn]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, List.mem_attach _ _, List.mem_append_left _ ih⟩))
  | @arm arms other a ha _ ih =>
    cases other <;> (rw [namesIn]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, List.mem_attach _ _, List.mem_append_right _ ih⟩))
  | other _ ih => rw [namesIn]; exact List.mem_append_right _ ih
  | lamParam hp => rw [namesIn]; exact List.mem_append_left _ hp
  | lamBody _ ih => rw [namesIn]; exact List.mem_append_right _ ih

/-- Each meaning of `ρ` is the same of moments alike but for `X`. -/
def AllResp (X : _root_.String → Prop) (ρ : Scope U) : Prop := ∀ x v, ρ.lookup x = some v → RespMeaning X v

theorem AllResp.append {X : _root_.String → Prop} {A B : Scope U} (hA : AllResp X A) (hB : AllResp X B) :
    AllResp X (A ++ B) := fun x v hv => by
  rw [List.lookup_append] at hv
  cases hl : A.lookup x with
  | some w => rw [hl] at hv; cases hv; exact hA x _ hl
  | none => rw [hl] at hv; exact hB x v (by simpa using hv)

theorem AllResp.cons {X : _root_.String → Prop} {ρ : Scope U} {y : _root_.String} {v : Meaning U}
    (hv : RespMeaning X v) (h : AllResp X ρ) : AllResp X ((y, v) :: ρ) :=
  AllResp.append (A := [(y, v)]) (fun x w hw => by
    simp only [List.lookup] at hw; split at hw <;> first | (cases hw; exact hv) | cases hw) h

theorem lookup_cons_prime {ρ : Scope U} {y : _root_.String} {v : Meaning U} (hy : y ≠ "'")
    (h : ρ.lookup "'" = none) : ((y, v) :: ρ).lookup "'" = none := by
  simp only [List.lookup, show ("'" == y) = false by simp [Ne.symm hy], h]

/-- Where no name of `e` is `'` or of `X`, `e` is framed in a scope whose
meanings are. -/
theorem frameIn_of {X : _root_.String → Prop} {ρ : Scope U} {e : Expr} (hρ : AllResp X ρ)
    (h' : ρ.lookup "'" = none) (hn : ∀ z ∈ namesIn e, z ≠ "'" ∧ ¬ X z) : FrameIn X ρ e :=
  ⟨h', fun hp => (hn _ (nowMentions_namesIn hp)).1 rfl,
    fun x hx => ⟨fun _ => (hn x (nowMentions_namesIn hx)).2, fun v hv => hρ x v hv⟩⟩

/-- A definition of the scope reads no `'` nor a name of `X`, and has no
parameter `'`. -/
def defFrame? (isX : _root_.String → Bool) (q : _root_.String × List _root_.String × Expr) : Bool :=
  q.1 != "'" && !q.2.1.contains "'" && (namesIn q.2.2).all fun z => z != "'" && !isX z

/-- Definitions made in sequence over a framed scope, each `defFrame?`,
leave it framed. -/
theorem foldDefs_frame {isX : _root_.String → Bool} :
    ∀ (l : List (_root_.String × List _root_.String × Expr)) (ρ : Scope U),
      l.all (defFrame? isX) = true → AllResp (fun z => isX z = true) ρ → ρ.lookup "'" = none →
      AllResp (fun z => isX z = true) (l.foldl (fun ρ (x, ps, d) =>
        (x, if ps.isEmpty then .exp (M.den ρ d) else .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ) ρ) ∧
      (l.foldl (fun ρ (x, ps, d) =>
        (x, if ps.isEmpty then .exp (M.den ρ d) else .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ) ρ).lookup "'" = none
  | [], _, _, hρ, h' => ⟨hρ, h'⟩
  | (x, ps, d) :: l, ρ, hl, hρ, h' => by
    rw [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨hq, hl⟩ := hl
    simp only [defFrame?, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true] at hq
    obtain ⟨⟨hx, hps⟩, hd⟩ := hq
    have hn : ∀ z ∈ namesIn d, z ≠ "'" ∧ ¬ isX z = true := fun z hz => by
      have := hd z hz
      exact ⟨this.1, by simp [this.2]⟩
    have hps' : "'" ∉ ps := fun hp => by simp_all
    refine foldDefs_frame l _ hl (AllResp.cons ?_ hρ) (lookup_cons_prime hx h')
    split
    · exact den_frame d (frameIn_of hρ h' hn)
    · exact fun as ha => den_frame d (frameIn_of (AllResp.append (bindParams_frame ha) hρ)
        (by rw [List.lookup_append, bindParams_prime hps']; exact h') hn)

/-- The names the twin of an `ENABLED` renames to, `x^j`, and only
operators of one character besides: a `^` and at least two characters. -/
def marked? (z : _root_.String) : Bool := z.toList.contains '^' && 2 ≤ z.length

theorem marked?_rename {x j : _root_.String} (hj : j ≠ "") : marked? (x ++ "^" ++ j) = true := by
  have hl : 0 < j.length := by
    rcases Nat.eq_zero_or_pos j.length with h | h
    · exact absurd (String.length_eq_zero_iff.1 h) hj
    · exact h
  unfold marked?
  rw [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · simp [String.toList_append]
  · have : "^".length = 1 := by decide
    simp [String.length_append]; omega

/-- The prelude's operators are the same of moments alike but for the
marked names. -/
theorem preludeScope_frame :
    AllResp (fun z => marked? z = true) M.preludeScope ∧ M.preludeScope.lookup "'" = none :=
  foldDefs_frame prelude [] (by decide +kernel) (fun _ _ h => by cases h) rfl

/-- Constants' values are framed: each is the same of every moment. -/
theorem constScope_frame {X : _root_.String → Prop} {ι : _root_.String → U} :
    ∀ (Γ : List (_root_.String × Val)), (∀ p ∈ Γ, p.1 ≠ "'") →
      AllResp X (M.constScope ι Γ) ∧ (M.constScope ι Γ).lookup "'" = none
  | [], _ => ⟨fun _ _ h => (by cases h), rfl⟩
  | p :: Γ, h => by
    obtain ⟨hA, h'⟩ := constScope_frame Γ fun q hq => h q (.tail _ hq)
    exact ⟨AllResp.cons (respE_const _) hA, lookup_cons_prime (h p (.head _)) h'⟩

/-- Definitions none of which applies itself are framed in sequence, as
`foldDefs_frame` has them: `scopeOf` writes each out by `opOf_plain`. -/
theorem scopeOf_frame {isX : _root_.String → Bool} :
    ∀ (l : List (_root_.String × List _root_.String × Expr)) (ρ : Scope U),
      l.all (defFrame? isX) = true → (∀ q ∈ l, ¬ Mentions q.1 q.2.2 ∨ q.1 ∈ q.2.1) →
      AllResp (fun z => isX z = true) ρ → ρ.lookup "'" = none →
      AllResp (fun z => isX z = true) (M.scopeOf ρ l) ∧ (M.scopeOf ρ l).lookup "'" = none := by
  intro l ρ hl hr
  suffices M.scopeOf ρ l = l.foldl (fun ρ (x, ps, d) =>
      (x, if ps.isEmpty then .exp (M.den ρ d) else .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ) ρ by
    rw [this]; exact foldDefs_frame l ρ hl
  clear hl
  induction l generalizing ρ with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨x, ps, d⟩ := q
    rw [scopeOf_cons, List.foldl_cons, ← ih _ fun q hq => hr q (.tail _ hq)]
    simp only [meaningOf, M.opOf_plain (hr _ (.head _))]

/-- Where an instance marks `ENABLED A` and its scope and twin `t` are
framed, `atomIn` is `ENABLED t` of the moment itself: the current values
it gives the marked names `x^j` are read by nothing. -/
theorem atomIn_marked {ι : _root_.String → U} {κ : Scope U}
    {defs : List (_root_.String × List _root_.String × Expr)} {ρ : Env} {y t : Expr}
    {xs : List (_root_.String × _root_.String)} (hm : enabledMarks y = some (xs, t))
    (hxs : ∀ p ∈ xs, marked? p.1 = true)
    (hF : FrameIn (fun z => marked? z = true)
      (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) defs) t) (m : Moment U) :
    atomIn M ι κ defs ρ (.op "ENABLED" [y]) m =
      M.ofProp (∃ n, M.holds (semIn M ι κ defs ρ t { cur := m.cur, nxt := n })) := by
  unfold atomIn
  simp only [hm]
  refine congrArg M.ofProp (propext (exists_congr fun n => iff_of_eq (congrArg M.holds
    (den_frame t hF _ _ ⟨rfl, rfl, fun z hz => ?_⟩))))
  show (match xs.lookup z with | some w => _ | none => m.cur z) = m.cur z
  cases h : xs.lookup z with
  | none => rfl
  | some w => exact absurd (hxs _ (mem_of_lookup h)) hz

end Manyanlib.Ref.Spec.Model
