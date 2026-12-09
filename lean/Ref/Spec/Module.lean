import Ref.Spec.Correct

/-!
# A module's definitions

`den` reads of its scope only the names an expression mentions
(`den_local`).
-/
namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U}

/-- The names `den` may look up in `e`: its names and operators, an
operator's parameters, and those of what it is made of. -/
inductive Mentions (x : _root_.String) : Expr → Prop
  | name : Mentions x (.name x)
  | op {args : List Expr} : Mentions x (.op x args)
  | arg {o : _root_.String} {args : List Expr} {a : Expr} : a ∈ args → Mentions x a → Mentions x (.op o args)
  | bindSet {b y s body} : Mentions x s → Mentions x (.bind b y s body)
  | bindBody {b y s body} : Mentions x body → Mentions x (.bind b y s body)
  | param {y ps d body} : x ∈ ps → Mentions x (.letIn y ps d body)
  | letDef {y ps d body} : Mentions x d → Mentions x (.letIn y ps d body)
  | letBody {y ps d body} : Mentions x body → Mentions x (.letIn y ps d body)
  | field {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → Mentions x fe.2 → Mentions x (.record fs)
  | exceptFcn {f us} : Mentions x f → Mentions x (.except f us)
  | exceptKey {f} {us : List (List Expr × Expr)} {q k} : q ∈ us → k ∈ q.1 → Mentions x k → Mentions x (.except f us)
  | exceptVal {f} {us : List (List Expr × Expr)} {q} : q ∈ us → Mentions x q.2 → Mentions x (.except f us)
  | guard {arms : List (Expr × Expr)} {other a} : a ∈ arms → Mentions x a.1 → Mentions x (.case arms other)
  | arm {arms : List (Expr × Expr)} {other a} : a ∈ arms → Mentions x a.2 → Mentions x (.case arms other)
  | other {arms o} : Mentions x o → Mentions x (.case arms (some o))

/-- Scopes that look up alike the names `e` mentions. -/
def Agree (ρ ρ' : Scope U) (e : Expr) : Prop := ∀ x, Mentions x e → ρ.lookup x = ρ'.lookup x

theorem Agree.cons {ρ ρ' : Scope U} {e : Expr} (a : Agree ρ ρ' e) (y : _root_.String) (m : Meaning U) :
    Agree ((y, m) :: ρ) ((y, m) :: ρ') e := fun x hx => by
  simp only [List.lookup]
  split <;> first | rfl | exact a x hx

theorem Agree.append {ρ ρ' : Scope U} {e : Expr} (a : Agree ρ ρ' e) (l : Scope U) :
    Agree (l ++ ρ) (l ++ ρ') e := fun x hx => by
  rw [List.lookup_append, List.lookup_append, a x hx]

theorem denArgs_congr {ρ ρ' : Scope U} : ∀ {args : List Expr}, (∀ a ∈ args, M.den ρ a = M.den ρ' a) →
    (∀ g, .name g ∈ args → ρ.lookup g = ρ'.lookup g) → (∀ a ∈ args, ∀ ps b, a ≠ .lambda ps b) →
    M.denArgs ρ args = M.denArgs ρ' args
  | [], _, _, _ => by rw [denArgs, denArgs]
  | a :: args, hd, hl, hn => by
    have ih := denArgs_congr (args := args) (fun b hb => hd b (.tail _ hb))
      (fun g hg => hl g (.tail _ hg)) (fun b hb => hn b (.tail _ hb))
    have e1 := hd a (.head _)
    cases a with
    | name g =>
      have := hl g (.head _)
      simp only [denArgs, this, ih, e1]
    | lambda ps b => exact absurd rfl (hn _ (.head _) ps b)
    | _ => simp only [denArgs, ih, e1]

theorem den_op_congr {ρ ρ' : Scope U} {o : _root_.String} {args : List Expr} (a : Agree ρ ρ' (.op o args))
    (hd : ∀ e ∈ args, M.den ρ e = M.den ρ' e) (hn : ∀ e ∈ args, ∀ ps b, e ≠ .lambda ps b) :
    M.den ρ (.op o args) = M.den ρ' (.op o args) := by
  rw [den, den, a o .op, denArgs_congr hd (fun g hg => a g (.arg hg .name)) hn, denList_eq, denList_eq,
    List.map_congr_left hd]

omit M in
theorem Core.not_lambda {O : List _root_.String} {e : Expr} (ce : Core O e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases ce <;> nofun

/-- `den` reads of its scope only the names `e` mentions. -/
theorem den_local {O : List _root_.String} {e : Expr} (ce : Core O e) :
    ∀ {ρ ρ' : Scope U}, Agree ρ ρ' e → M.den ρ e = M.den ρ' e := by
  induction ce with
  | bool | int | str => intros; rfl
  | name => intro ρ ρ' a; rw [den, den, a _ .name]
  | op _ hargs ih | call _ hargs ih | pre _ hargs ih =>
    intro ρ ρ' a
    exact den_op_congr a (fun e he => ih e he fun x hx => a x (.arg he hx)) fun e he => (hargs e he).not_lambda
  | prime ce ih | unchanged ce ih =>
    intro ρ ρ' a
    refine den_op_congr a (fun e he => ?_) fun e he => ?_
    · simp only [List.mem_singleton] at he; subst he; exact ih fun x hx => a x (.arg (.head _) hx)
    · simp only [List.mem_singleton] at he; subst he; exact ce.not_lambda
  | memNum _ ca ih =>
    intro ρ ρ' a
    refine den_op_congr a (fun e he => ?_) fun e he => ?_
    · rcases List.mem_cons.1 he with rfl | he
      · exact ih fun x hx => a x (.arg (.head _) hx)
      · simp only [List.mem_singleton] at he; subst he
        rw [den, den, a _ (.arg (.tail _ (.head _)) .name)]
    · rcases List.mem_cons.1 he with rfl | he
      · exact ca.not_lambda
      · simp only [List.mem_singleton] at he; subst he; nofun
  | @bind _ b _ s _ _ _ _ cs _ ihs ihb =>
    intro ρ ρ' a
    have hS := ihs fun x hx => a x (.bindSet hx)
    have hB : ∀ (y : _root_.String) (u : U), M.den ((y, .exp fun _ => u) :: ρ) _ = M.den ((y, .exp fun _ => u) :: ρ') _ :=
      fun y u => ihb ((show Agree ρ ρ' _ from fun x hx => a x (.bindBody hx)).cons y _)
    have hany : s ≠ .name "$any" := by rintro rfl; cases cs with | name _ h => exact h (by simp)
    cases b <;> first | contradiction | (rw [den, den] <;> first | exact hany | simp only [hS, hB])
  | letIn _ _ _ ihd ihb =>
    intro ρ ρ' a
    rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
    rw [ihd fun x hx => a x (.letDef hx)]
    exact ihb ((show Agree ρ ρ' _ from fun x hx => a x (.letBody hx)).cons _ _)
  | @letOp _ _ ps d _ _ hps _ _ _ ihd ihb =>
    intro ρ ρ' a
    rw [den, den]; simp only [List.isEmpty_iff, hps, ↓reduceIte]
    have hF : ∀ as, M.den (M.bindParams ps as ++ ρ) d = M.den (M.bindParams ps as ++ ρ') d := fun as =>
      ihd fun x hx => by rw [List.lookup_append, List.lookup_append, a x (.letDef hx)]
    simp only [hF]
    exact ihb ((show Agree ρ ρ' _ from fun x hx => a x (.letBody hx)).cons _ _)
  | record _ ih =>
    intro ρ ρ' a
    rw [den, den, denFields_eq, denFields_eq,
      List.map_congr_left (f := fun fe => M.den ρ fe.2) fun fe hfe => ih fe hfe fun x hx => a x (.field hfe hx)]
  | except _ _ _ ihf ihk ihv =>
    intro ρ ρ' a
    rw [den, den, denUpdates_eq, denUpdates_eq, ihf fun x hx => a x (.exceptFcn hx)]
    congr 1; funext m; congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [List.map_congr_left fun k hk => ihk q hq k hk fun x hx => a x (.exceptKey hq hk hx)]
    congr 1; funext old
    rw [ihv q hq ((show Agree ρ ρ' _ from fun x hx => a x (.exceptVal hq hx)).cons _ _)]
  | @case _ arms other _ _ _ ihg iha iho =>
    intro ρ ρ' a
    have hA := List.map_congr_left (l := arms) (f := fun q => (M.den ρ q.1, M.den ρ q.2))
      (g := fun q => (M.den ρ' q.1, M.den ρ' q.2)) fun q hq => by
        rw [ihg q hq fun x hx => a x (.guard hq hx), iha q hq fun x hx => a x (.arm hq hx)]
    cases other with
    | none => rw [den, den, denArms_eq, denArms_eq, hA]
    | some o => rw [den, den, denArms_eq, denArms_eq, hA, iho o rfl fun x hx => a x (.other hx)]

end Ref.Spec.Model
