import Manyanlib.Ref.Spec.Den

/-!
# Runs of definitions

Facts of `runsBy` and `runFold` (`Den.lean`): units relabelled run alike
(`runFold_map`), and units none of which mentions a definition after it
run one by one (`runsBy_flat`).
-/

namespace Manyanlib.Ref.Spec
namespace Model
variable {U : Type u} (M : Model U)

omit M in
theorem cutBy_map {τ τ' : Type v} {d : τ → List _root_.String} {d' : τ' → List _root_.String}
    {m : _root_.String → τ → Prop} {m' : _root_.String → τ' → Prop} (f : τ → τ')
    (hd : ∀ u, d' (f u) = d u) (hm : ∀ y u, m' y (f u) = m y u) (g post : List τ) :
    cutBy d' m' (g.map f) (post.map f) = cutBy d m g post := by
  unfold cutBy
  have hp : ∀ k, (∀ u ∈ g.map f ++ (post.map f).take k, ∀ y ∈ ((post.map f).drop k).flatMap d', ¬ m' y u) =
      (∀ u ∈ g ++ post.take k, ∀ y ∈ (post.drop k).flatMap d, ¬ m y u) := fun k => by
    rw [← List.map_take, ← List.map_drop, ← List.map_append, List.flatMap_map]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hd, hm]
  simp only [List.length_map]
  congr 2
  funext k
  rw [hp k]

omit M in
theorem runsBy_map {τ τ' : Type v} {d : τ → List _root_.String} {d' : τ' → List _root_.String}
    {m : _root_.String → τ → Prop} {m' : _root_.String → τ' → Prop} (f : τ → τ')
    (hd : ∀ u, d' (f u) = d u) (hm : ∀ y u, m' y (f u) = m y u) :
    ∀ l : List τ, runsBy d' m' (l.map f) = (runsBy d m l).map (·.map f)
  | [] => by simp [runsBy]
  | u :: post => by
    have hc := cutBy_map f hd hm [u] post
    rw [List.map_singleton] at hc
    rw [List.map_cons, runsBy, runsBy, hc, ← List.map_take, ← List.map_drop, runsBy_map f hd hm (post.drop _)]
    simp
termination_by l => l.length
decreasing_by simp; omega

omit M in
/-- Relations alike on units of `l` and the names they make cut alike. -/
theorem cutBy_congr {τ : Type v} {d : τ → List _root_.String} {m m' : _root_.String → τ → Prop} {l : List τ}
    (h : ∀ u ∈ l, ∀ y ∈ l.flatMap d, (m y u ↔ m' y u)) {g post : List τ} (hg : ∀ u ∈ g, u ∈ l)
    (hp : ∀ u ∈ post, u ∈ l) : cutBy d m g post = cutBy d m' g post := by
  unfold cutBy
  have e : ∀ k, (∀ u ∈ g ++ post.take k, ∀ y ∈ (post.drop k).flatMap d, ¬ m y u) =
      (∀ u ∈ g ++ post.take k, ∀ y ∈ (post.drop k).flatMap d, ¬ m' y u) := fun k => by
    refine propext (forall_congr' fun u => forall_congr' fun hu => forall_congr' fun y => forall_congr' fun hy =>
      not_congr (h u ?_ y ?_))
    · rcases List.mem_append.1 hu with hu | hu
      · exact hg u hu
      · exact hp u (List.mem_of_mem_take hu)
    · obtain ⟨v, hv, hy⟩ := List.mem_flatMap.1 hy
      exact List.mem_flatMap.2 ⟨v, hp v (List.mem_of_mem_drop hv), hy⟩
  congr 2
  funext k
  rw [e k]

omit M in
/-- Relations alike on units of `l` and the names they make run `l` alike. -/
theorem runsBy_congr {τ : Type v} {d : τ → List _root_.String} {m m' : _root_.String → τ → Prop} :
    ∀ (l : List τ), (∀ u ∈ l, ∀ y ∈ l.flatMap d, (m y u ↔ m' y u)) → runsBy d m l = runsBy d m' l
  | [], _ => by simp [runsBy]
  | u :: post, h => by
    have hc : cutBy d m [u] post = cutBy d m' [u] post :=
      cutBy_congr h (fun v hv => by simp at hv; simp [hv]) (fun v hv => .tail _ hv)
    rw [runsBy, runsBy, hc, runsBy_congr (post.drop _) fun v hv y hy => h v
      (.tail _ (List.mem_of_mem_drop hv)) y (by
        obtain ⟨w, hw, hy⟩ := List.mem_flatMap.1 hy
        exact List.mem_flatMap.2 ⟨w, .tail _ (List.mem_of_mem_drop hw), hy⟩)]
termination_by l => l.length
decreasing_by simp; omega

omit M in
theorem ite_pos {P : Prop} (h : P) {α : Sort _} {a b : α} : @ite α P (Classical.propDecidable P) a b = a := by
  simp [h]

omit M in
theorem ite_neg {P : Prop} (h : ¬ P) {α : Sort _} {a b : α} : @ite α P (Classical.propDecidable P) a b = b := by
  simp [h]

omit M in
theorem zipWith_snd {α β : Type _} {γ : Type _} {a : α → γ} : ∀ (A : List α) (K : List β), A.length = K.length →
    (A.zipWith (fun e p => (a e, p)) K).map (·.2) = K
  | [], [], _ => rfl
  | _ :: A, _ :: K, h => by simp only [List.zipWith_cons_cons, List.map_cons, zipWith_snd A K (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

omit M in
theorem readOffAt_length (G : _root_.Nat × List (Arg U) × Moment U → U) :
    ∀ i (ks : List (_root_.String × Bool)), (readOffAt G i ks).length = ks.length
  | _, [] => rfl
  | i, _ :: ks => by simp [readOffAt, readOffAt_length G (i + 1) ks]

theorem knot_length (mean : Scope U → Scope U) : (M.knot mean).length = (mean []).length := by
  simp [knot, readOff, readOffAt_length, knotKinds]

/-- What a run defines, as names and meanings, depends only on its units'
names and meanings. -/
theorem runFold_map {τ τ' : Type v} {d : τ → List _root_.String} {d' : τ' → List _root_.String}
    {m : _root_.String → τ → Prop} {m' : _root_.String → τ' → Prop} (f : τ → τ')
    (hd : ∀ u, d' (f u) = d u) (hm : ∀ y u, m' y (f u) = m y u)
    {E : List _root_.String → Scope U → τ → List (Bool × _root_.String × Meaning U)}
    {E' : List _root_.String → Scope U → τ' → List (Bool × _root_.String × Meaning U)}
    (hE : ∀ s s' ρ u, (E' s ρ (f u)).map (·.2) = (E s' ρ u).map (·.2))
    (s0 s0' : List _root_.String) (base : Scope U) (l : List τ) :
    (M.runFold d' m' E' s0' base (l.map f)).map (·.2) = (M.runFold d m E s0 base l).map (·.2) := by
  unfold runFold
  rw [runsBy_map f hd hm]
  generalize runsBy d m l = rs
  -- each run's meanings, by its units', the names before it aside
  have hmean : ∀ (g : List τ) (o o' : List (Bool × _root_.String × Meaning U)), o'.map (·.2) = o.map (·.2) →
      ∀ ρr (a a' : List (Bool × _root_.String × Meaning U)), a'.map (·.2) = a.map (·.2) →
      ((g.map f).foldl (fun acc u =>
          E' (acc.map (·.2.1) ++ o'.map (·.2.1) ++ s0') (ρr ++ acc.map (·.2) ++ o'.map (·.2) ++ base) u ++ acc) a').map (·.2) =
        (g.foldl (fun acc u =>
          E (acc.map (·.2.1) ++ o.map (·.2.1) ++ s0) (ρr ++ acc.map (·.2) ++ o.map (·.2) ++ base) u ++ acc) a).map (·.2) := by
    intro g o o' ho ρr
    induction g with
    | nil => intro a a' h; exact h
    | cons u g ih =>
      intro a a' h
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      rw [List.map_append, List.map_append, h, ho, hE]
  have hcond : ∀ g : List τ, (∃ u ∈ g.map f, ∃ y ∈ (g.map f).flatMap d', m' y u) = (∃ u ∈ g, ∃ y ∈ g.flatMap d, m y u) :=
    fun g => by
      simp only [List.flatMap_map, hd]
      apply propext
      simp only [List.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, y, hy, h⟩; exact ⟨a, ha, y, hy, hm y a ▸ h⟩
      · rintro ⟨a, ha, y, hy, h⟩; exact ⟨f a, ⟨a, ha, rfl⟩, y, hy, (hm y a).symm ▸ h⟩
  suffices key : ∀ (rs : List (List τ)) (o o' : List (Bool × _root_.String × Meaning U)), o'.map (·.2) = o.map (·.2) →
      ((rs.map (·.map f)).foldl (M.runStep d' m' E' s0' base) o').map (·.2) =
        (rs.foldl (M.runStep d m E s0 base) o).map (·.2) from key rs [] [] rfl
  intro rs
  induction rs with
  | nil => intro o o' h; exact h
  | cons g rs ih =>
    intro o o' ho
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    unfold runStep
    rw [List.map_append, List.map_append, hcond g]
    refine congr (congrArg HAppend.hAppend ?_) ho
    have hk : (fun ρr => ((g.map f).foldl (fun acc u =>
          E' (acc.map (·.2.1) ++ o'.map (·.2.1) ++ s0') (ρr ++ acc.map (·.2) ++ o'.map (·.2) ++ base) u ++ acc) []).map (·.2)) =
        fun ρr => (g.foldl (fun acc u =>
          E (acc.map (·.2.1) ++ o.map (·.2.1) ++ s0) (ρr ++ acc.map (·.2) ++ o.map (·.2) ++ base) u ++ acc) []).map (·.2) :=
      funext fun ρr => hmean g o o' ho ρr [] [] rfl
    by_cases hc : ∃ u ∈ g, ∃ y ∈ g.flatMap d, m y u
    · rw [ite_pos hc, ite_pos hc,
        zipWith_snd _ _ (by rw [knot_length, List.length_map]), zipWith_snd _ _ (by rw [knot_length, List.length_map]), hk]
    · rw [ite_neg hc, ite_neg hc]
      exact hmean g o o' ho [] [] [] rfl

omit M in
/-- Units none of which mentions a definition after it run one by one. -/
theorem runsBy_flat {τ : Type v} {d : τ → List _root_.String} {m : _root_.String → τ → Prop} :
    ∀ l : List τ, (∀ pre u post, l = pre ++ u :: post → ∀ y ∈ post.flatMap d, ¬ m y u) →
      runsBy d m l = l.map ([·])
  | [] , _ => by simp [runsBy]
  | u :: post, h => by
    have h0 : cutBy d m [u] post = 0 := by
      have hp := h [] u post rfl
      unfold cutBy
      rw [List.range_succ_eq_map, List.find?_cons]
      split
      · rfl
      · rename_i hf
        exact absurd (@of_decide_eq_false _ (Classical.propDecidable _) hf) (by simpa using hp)
    rw [runsBy, h0, List.take_zero, List.drop_zero,
      runsBy_flat post fun pre u' post' e => h (u :: pre) u' post' (by rw [e]; rfl)]
    rfl

/-- Of definitions none of which reads their own names, `knotFn` is
their meanings' values. -/
theorem knotFn_const {mean : Scope U → Scope U} (hc : ∀ G, mean (readOff (knotKinds mean) G) = mean []) :
    M.knotFn mean = fun a => (((mean [])[a.1]?).map (·.2.at a.2)).getD M.default := by
  have hb : M.knotBody mean = fun _ a => (((mean [])[a.1]?).map (·.2.at a.2)).getD M.default :=
    funext fun G => funext fun a => by simp only [knotBody, hc]
  unfold knotFn
  rw [hb]
  split
  · next h => exact funext (Classical.choose_spec h)
  · next h => exact absurd ⟨_, fun a => rfl⟩ h

omit M in
/-- The cut `cutBy` makes: nothing of `g` and the units it takes mentions
a definition after them. -/
theorem cutBy_spec {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) (g post : List τ) :
    ∀ u ∈ g ++ post.take (cutBy d m g post), ∀ y ∈ (post.drop (cutBy d m g post)).flatMap d, ¬ m y u := by
  unfold cutBy
  cases hf : (List.range (post.length + 1)).find? (fun k => @decide
      (∀ u ∈ g ++ post.take k, ∀ y ∈ (post.drop k).flatMap d, ¬ m y u) (Classical.propDecidable _)) with
  | none => simp
  | some k =>
    have := List.find?_some hf
    exact @of_decide_eq_true _ (Classical.propDecidable _) this

omit M in
/-- And it is the least: at each shorter cut, something before mentions
a definition after. -/
theorem cutBy_min {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) (g post : List τ) :
    ∀ k < cutBy d m g post, ∃ u ∈ g ++ post.take k, ∃ y ∈ (post.drop k).flatMap d, m y u := by
  intro k hk
  unfold cutBy at hk
  cases hf : (List.range (post.length + 1)).find? (fun k => @decide
      (∀ u ∈ g ++ post.take k, ∀ y ∈ (post.drop k).flatMap d, ¬ m y u) (Classical.propDecidable _)) with
  | none =>
    rw [hf] at hk
    have := (List.find?_range_eq_none.1 hf) k (by simp at hk; omega)
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    exact Classical.byContradiction fun hn => this fun u hu y hy hm => hn ⟨u, hu, y, hy, hm⟩
  | some i =>
    rw [hf] at hk
    have := ((List.find?_range_eq_some.1 hf).2.2 k (by simpa using hk))
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    exact Classical.byContradiction fun hn => this fun u hu y hy hm => hn ⟨u, hu, y, hy, hm⟩

omit M in
theorem runsBy_cons {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) (u : τ) (post : List τ) :
    runsBy d m (u :: post) = (u :: post.take (cutBy d m [u] post)) :: runsBy d m (post.drop (cutBy d m [u] post)) := by
  rw [runsBy]

omit M in
theorem runsBy_flatten {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) :
    ∀ l : List τ, (runsBy d m l).flatten = l
  | [] => by simp [runsBy]
  | u :: post => by
    rw [runsBy_cons, List.flatten_cons, runsBy_flatten d m (post.drop _)]
    simp
termination_by l => l.length
decreasing_by simp; omega

/-- Relations alike on units of `l` and the names they make fold `l` alike. -/
theorem runFold_congr {τ : Type v} {d : τ → List _root_.String} {m m' : _root_.String → τ → Prop}
    (E : List _root_.String → Scope U → τ → List (Bool × _root_.String × Meaning U)) (s0 : List _root_.String)
    (base : Scope U) {l : List τ} (h : ∀ u ∈ l, ∀ y ∈ l.flatMap d, (m y u ↔ m' y u)) :
    M.runFold d m E s0 base l = M.runFold d m' E s0 base l := by
  unfold runFold
  rw [runsBy_congr l h]
  have hs : ∀ g ∈ runsBy d m' l, ∀ u ∈ g, u ∈ l := fun g hg u hu => by
    rw [← runsBy_flatten d m' l]; exact List.mem_flatten.2 ⟨g, hg, hu⟩
  generalize runsBy d m' l = rs at hs
  suffices key : ∀ out, rs.foldl (M.runStep d m E s0 base) out = rs.foldl (M.runStep d m' E s0 base) out from key []
  induction rs with
  | nil => intro; rfl
  | cons g rs ih =>
    intro out
    specialize ih (fun g' hg' => hs g' (.tail _ hg'))
    have hc : (∃ u ∈ g, ∃ y ∈ g.flatMap d, m y u) = (∃ u ∈ g, ∃ y ∈ g.flatMap d, m' y u) :=
      propext (exists_congr fun u => and_congr_right fun hu => exists_congr fun y => and_congr_right fun hy =>
        h u (hs g (.head _) u hu) y (by
          obtain ⟨w, hw, hy⟩ := List.mem_flatMap.1 hy
          exact List.mem_flatMap.2 ⟨w, hs g (.head _) w hw, hy⟩))
    have hg : M.runStep d m E s0 base out g = M.runStep d m' E s0 base out g := by
      unfold runStep; dsimp only; rw [hc]
    rw [List.foldl_cons, List.foldl_cons, hg, ih]

omit M in
/-- A run mentions nothing of the runs after it. -/
theorem runsBy_cut {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) :
    ∀ (l : List τ) (pre : List (List τ)) (g : List τ) (rest : List (List τ)), runsBy d m l = pre ++ g :: rest →
      ∀ u ∈ g, ∀ y ∈ rest.flatten.flatMap d, ¬ m y u
  | [], pre, g, rest, h => by simp [runsBy] at h
  | u :: post, pre, g, rest, h => by
    rw [runsBy_cons] at h
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [runsBy_flatten]
      exact fun u' hu' => cutBy_spec d m [u] post u' (by simpa using hu')
    | cons r pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact runsBy_cut d m (post.drop _) pre g rest h.2
termination_by l => l.length
decreasing_by simp; omega

omit M in
/-- Where each unit from one that mentions a definition at or after it to
that definition is `P`, each unit of a run that mentions one of its own
definitions is. -/
theorem runsBy_span {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) (P : τ → Prop) :
    ∀ (l : List τ), (∀ i j (hj : j < l.length) (hij : i ≤ j), (∃ y ∈ d l[j], m y (l[i]'(by omega))) →
        ∀ k (hk : k ≤ j), i ≤ k → P (l[k]'(by omega))) →
      ∀ g ∈ runsBy d m l, (∃ u ∈ g, ∃ y ∈ g.flatMap d, m y u) → ∀ v ∈ g, P v
  | [], _, g, hg, _ => by simp [runsBy] at hg
  | u :: post, hs, g, hg, hr => by
    rw [runsBy_cons] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · have hmin := cutBy_min d m [u] post
      generalize cutBy d m [u] post = c at hmin hr
      intro v hv
      -- `v` is the `p`th unit, `p ≤ c`
      obtain ⟨p, hp, hpc, rfl⟩ : ∃ p, ∃ hp : p < (u :: post).length, p ≤ c ∧ (u :: post)[p] = v := by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨0, by simp, by omega, rfl⟩
        · obtain ⟨t, ht, rfl⟩ := List.mem_take_iff_getElem.1 hv
          exact ⟨t + 1, by simp; omega, by omega, rfl⟩
      · rcases Nat.eq_zero_or_pos c with hc0 | hc0
        · -- a run of one: it mentions its own definition
          subst hc0
          obtain rfl : p = 0 := by omega
          obtain ⟨u', hu', y, hy, hm⟩ := hr
          simp only [List.take_zero, List.mem_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu' hy
          subst hu'
          exact hs 0 0 (by simp) (Nat.le_refl _) ⟨y, hy, hm⟩ 0 (Nat.le_refl _) (Nat.le_refl _)
        · -- the cut before `p` fails: a unit at or before it mentions one after
          obtain ⟨u', hu', y, hy, hm⟩ := hmin (p - 1) (by omega)
          rw [show [u] ++ post.take (p - 1) = (u :: post).take (p - 1 + 1) by simp] at hu'
          obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hu'
          obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.1 hy
          obtain ⟨s, hs', rfl⟩ := List.mem_drop_iff_getElem.1 hw
          have hj : p - 1 + s + 1 < (u :: post).length := by simp; omega
          have := hs i (p - 1 + s + 1) hj (by omega) ⟨y, by simpa using hyw, hm⟩ p (by omega) (by omega)
          exact this
    · revert hg
      generalize cutBy d m [u] post = c
      intro hg
      refine runsBy_span d m P (post.drop c) (fun i j hj hij h k hk hik => ?_) g hg hr
      have hj' : c + j + 1 < (u :: post).length := by simp at hj ⊢; omega
      have := hs (c + i + 1) (c + j + 1) hj' (by omega) (by simpa [List.getElem_drop] using h) (c + k + 1) (by omega) (by omega)
      simpa [List.getElem_drop] using this
termination_by l => l.length
decreasing_by simp; omega

/-- The meanings a run of definitions `g` above `ρ` gives where `ρr` gives
theirs, the latest first: `runStep`'s, of `scopeRec`'s definitions. -/
noncomputable def runMean (ρ : Scope U) (g : List (_root_.String × List _root_.String × Expr)) (ρr : Scope U) :
    Scope U :=
  g.foldl (fun acc q => (q.1, M.plainMeaning (ρr ++ acc ++ ρ) q.2.1 q.2.2) :: acc) []

/-- The scope a run bound to the function `H` gives. -/
noncomputable def knotScope (ρ : Scope U) (g : List (_root_.String × List _root_.String × Expr))
    (H : _root_.Nat × List (Arg U) × Moment U → U) : Scope U :=
  readOff (knotKinds (M.runMean ρ g)) H

omit M in
theorem foldl_cons_len {α β : Type _} (F : List α → β → α) : ∀ (l : List β) (acc : List α),
    ∃ X, l.foldl (fun acc q => F acc q :: acc) acc = X ++ acc ∧ X.length = l.length
  | [], acc => ⟨[], rfl, rfl⟩
  | q :: l, acc => by
    obtain ⟨X, h, hl⟩ := foldl_cons_len F l (F acc q :: acc)
    exact ⟨X ++ [F acc q], by rw [List.foldl_cons, h]; simp, by simp [hl]⟩

theorem runMean_names (ρ ρr : Scope U) (g : List (_root_.String × List _root_.String × Expr)) :
    (M.runMean ρ g ρr).map (·.1) = (g.map (·.1)).reverse := by
  suffices h : ∀ acc : Scope U, (g.foldl (fun acc q => (q.1, M.plainMeaning (ρr ++ acc ++ ρ) q.2.1 q.2.2) :: acc)
      acc).map (·.1) = (g.map (·.1)).reverse ++ acc.map (·.1) by unfold runMean; simpa using h []
  induction g with
  | nil => intro acc; rfl
  | cons q g ih => intro acc; rw [List.foldl_cons, ih]; simp

/-- Where `q` is a definition of the run, `g = g1 ++ q :: g2`: its meaning,
at index `g2.length`, in the scope of those before it. -/
theorem runMean_at (ρ ρr : Scope U) (g1 g2 : List (_root_.String × List _root_.String × Expr))
    (q : _root_.String × List _root_.String × Expr) :
    ∃ A, M.runMean ρ (g1 ++ q :: g2) ρr = A ++ (q.1, M.plainMeaning (ρr ++ M.runMean ρ g1 ρr ++ ρ) q.2.1 q.2.2) ::
      M.runMean ρ g1 ρr ∧ A.length = g2.length := by
  unfold runMean
  rw [List.foldl_append, List.foldl_cons]
  exact foldl_cons_len (fun acc q => (q.1, M.plainMeaning (ρr ++ acc ++ ρ) q.2.1 q.2.2)) g2 _

omit M in
theorem readOffAt_lookup (G : _root_.Nat × List (Arg U) × Moment U → U) (x : _root_.String)
    (B : List (_root_.String × Bool)) : ∀ (i : _root_.Nat) (A : List (_root_.String × Bool)), x ∉ A.map (·.1) →
    (readOffAt G i (A ++ (x, true) :: B)).lookup x = some (.op fun as m => G (i + A.length, as, m))
  | i, [], _ => by simp [readOffAt, List.lookup]
  | i, (y, b) :: A, hx => by
    have hy : (x == y) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hx (.head _)
    rw [List.cons_append, readOffAt, List.lookup, hy, readOffAt_lookup G x B (i + 1) A fun h => hx (.tail _ h)]
    simp only [List.length_cons, show i + 1 + A.length = i + (A.length + 1) by omega]

omit M in
theorem lookup_none_iff {α : Type _} {y : _root_.String} :
    ∀ {l : List (_root_.String × α)}, l.lookup y = none ↔ y ∉ l.map (·.1)
  | [] => by simp
  | (z, a) :: l => by
    by_cases hz : y = z
    · subst hz; simp [List.lookup]
    · have : (y == z) = false := by rw [beq_eq_false_iff_ne]; exact hz
      simp only [List.lookup, this, List.map_cons, List.mem_cons, hz, false_or]
      exact lookup_none_iff

omit M in
theorem lookup_shadow {α : Type _} {K R L : List (_root_.String × α)} (h : ∀ y ∈ R.map (·.1), y ∈ K.map (·.1))
    (y : _root_.String) : (K ++ R ++ L).lookup y = (K ++ L).lookup y := by
  rw [List.append_assoc, List.lookup_append, List.lookup_append, List.lookup_append]
  cases hk : K.lookup y with
  | some v => rfl
  | none =>
    have : R.lookup y = none := lookup_none_iff.2 fun hy => lookup_none_iff.1 hk (h y hy)
    simp [this]

/-- Of a run of operators with distinct names, `g = g1 ++ q :: g2`, bound
to `H`: `q` is `H` at index `g2.length`. -/
theorem knotScope_lookup (ρ : Scope U) {g1 g2 : List (_root_.String × List _root_.String × Expr)}
    {q : _root_.String × List _root_.String × Expr} (hn : ((g1 ++ q :: g2).map (·.1)).Nodup) (hq : q.2.1 ≠ [])
    (H : _root_.Nat × List (Arg U) × Moment U → U) :
    (M.knotScope ρ (g1 ++ q :: g2) H).lookup q.1 = some (.op fun as m => H (g2.length, as, m)) := by
  obtain ⟨A, hA, hl⟩ := M.runMean_at ρ [] g1 g2 q
  have hnames := M.runMean_names ρ [] (g1 ++ q :: g2)
  rw [hA] at hnames
  simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at hnames
  have hA1 : A.map (·.1) = (g2.map (·.1)).reverse :=
    (List.append_inj hnames (by simp [hl])).1
  have hx : q.1 ∉ A.map (·.1) := by
    rw [hA1, List.mem_reverse]
    intro h
    simp only [List.map_append, List.map_cons] at hn
    exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 h
  have hop : (M.plainMeaning ([] ++ M.runMean ρ g1 [] ++ ρ) q.2.1 q.2.2).isOp = true := by
    cases h : q.2.1 with
    | nil => exact absurd h hq
    | cons => simp [plainMeaning, h, Meaning.isOp]
  unfold knotScope readOff knotKinds
  simp only [hA, List.map_append, List.map_cons, hop]
  rw [readOffAt_lookup H q.1 _ 0 _ (by simpa [List.map_map, Function.comp_def] using hx)]
  simp [hl]

/-- And `knotBody` of the run at that index is `q`'s body, in the scope of
the run bound to `H` (and of those before `q`). -/
theorem knotBody_at (ρ : Scope U) {g1 g2 : List (_root_.String × List _root_.String × Expr)}
    {q : _root_.String × List _root_.String × Expr} (hq : q.2.1 ≠ [])
    (H : _root_.Nat × List (Arg U) × Moment U → U) (a : List (Arg U) × Moment U) :
    M.knotBody (M.runMean ρ (g1 ++ q :: g2)) H (g2.length, a) =
      M.den (M.bindParams q.2.1 a.1 ++ (M.knotScope ρ (g1 ++ q :: g2) H ++
        M.runMean ρ g1 (M.knotScope ρ (g1 ++ q :: g2) H) ++ ρ)) q.2.2 a.2 := by
  obtain ⟨A, hA, hl⟩ := M.runMean_at ρ (M.knotScope ρ (g1 ++ q :: g2) H) g1 g2 q
  have hne : q.2.1.isEmpty = false := by
    cases h : q.2.1 with
    | nil => exact absurd h hq
    | cons => rfl
  unfold knotBody
  rw [show readOff (knotKinds (M.runMean ρ (g1 ++ q :: g2))) H = M.knotScope ρ (g1 ++ q :: g2) H from rfl, hA,
    List.getElem?_append_right (by omega), hl, Nat.sub_self]
  simp [plainMeaning, hne, Meaning.at, List.append_assoc]

omit M in
theorem readOffAt_names (G : _root_.Nat × List (Arg U) × Moment U → U) :
    ∀ i (ks : List (_root_.String × Bool)), (readOffAt G i ks).map (·.1) = ks.map (·.1)
  | _, [] => rfl
  | i, _ :: ks => by simp [readOffAt, readOffAt_names G (i + 1) ks]

theorem knotScope_names (ρ : Scope U) (g : List (_root_.String × List _root_.String × Expr))
    (H : _root_.Nat × List (Arg U) × Moment U → U) : (M.knotScope ρ g H).map (·.1) = (g.map (·.1)).reverse := by
  unfold knotScope readOff knotKinds
  rw [readOffAt_names, List.map_map, ← M.runMean_names ρ [] g]
  rfl

omit M in
theorem runsBy_ne_nil {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) :
    ∀ l : List τ, ∀ g ∈ runsBy d m l, g ≠ []
  | [], g, hg => by simp [runsBy] at hg
  | u :: post, g, hg => by
    rw [runsBy_cons] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · simp
    · exact runsBy_ne_nil d m (post.drop _) g hg
termination_by l => l.length
decreasing_by simp; omega

end Model
end Manyanlib.Ref.Spec
