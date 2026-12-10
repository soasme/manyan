import Ref.Spec.Eval

/-!
# The names an expression's meaning reads

`den` of an expression reads of its scope only the names the expression
mentions (`Mentions`); operators alike of alike arguments mean alike
(`den_op_congr`).
-/
namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U}

/-- The names `den` may look up in `e`: its names and operators, an
operator's parameters, `SelectSeq` of a `SelectSeq`, and those of what it
is made of. -/
inductive Mentions (x : _root_.String) : Expr → Prop
  | name : Mentions x (.name x)
  | op {args : List Expr} : Mentions x (.op x args)
  | arg {o : _root_.String} {args : List Expr} {a : Expr} : a ∈ args → Mentions x a → Mentions x (.op o args)
  | bindSet {b y s body} : Mentions x s → Mentions x (.bind b y s body)
  | bindBody {b y s body} : x ≠ y → Mentions x body → Mentions x (.bind b y s body)
  | select {y s body} : x = "SelectSeq" → Mentions x (.bind .select y s body)
  | param {y ps d body} : x ∈ ps → Mentions x (.letIn y ps d body)
  | letDef {y ps d body} : Mentions x d → Mentions x (.letIn y ps d body)
  | letBody {y ps d body} : x ≠ y → Mentions x body → Mentions x (.letIn y ps d body)
  | field {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → Mentions x fe.2 → Mentions x (.record fs)
  | fieldSet {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → Mentions x fe.2 → Mentions x (.recordSet fs)
  | exceptFcn {f us} : Mentions x f → Mentions x (.except f us)
  | exceptKey {f} {us : List (List Expr × Expr)} {q k} : q ∈ us → k ∈ q.1 → Mentions x k → Mentions x (.except f us)
  | exceptVal {f} {us : List (List Expr × Expr)} {q} : q ∈ us → Mentions x q.2 → Mentions x (.except f us)
  | guard {arms : List (Expr × Expr)} {other a} : a ∈ arms → Mentions x a.1 → Mentions x (.case arms other)
  | arm {arms : List (Expr × Expr)} {other a} : a ∈ arms → Mentions x a.2 → Mentions x (.case arms other)
  | other {arms o} : Mentions x o → Mentions x (.case arms (some o))
  | lamParam {ps e} : x ∈ ps → Mentions x (.lambda ps e)
  | lamBody {ps e} : Mentions x e → Mentions x (.lambda ps e)

/-- Scopes that look up alike the names `e` mentions. -/
def Agree (ρ ρ' : Scope U) (e : Expr) : Prop := ∀ x, Mentions x e → ρ.lookup x = ρ'.lookup x

theorem Agree.cons {ρ ρ' : Scope U} {e : Expr} (a : Agree ρ ρ' e) (y : _root_.String) (m : Meaning U) :
    Agree ((y, m) :: ρ) ((y, m) :: ρ') e := fun x hx => by
  simp only [List.lookup]
  split <;> first | rfl | exact a x hx

theorem Agree.append {ρ ρ' : Scope U} {e : Expr} (a : Agree ρ ρ' e) (l : Scope U) :
    Agree (l ++ ρ) (l ++ ρ') e := fun x hx => by
  rw [List.lookup_append, List.lookup_append, a x hx]

theorem lookup_append_congr {ρ ρ' : Scope U} {x : _root_.String} :
    ∀ (l : Scope U), (x ∉ l.map (·.1) → ρ.lookup x = ρ'.lookup x) → (l ++ ρ).lookup x = (l ++ ρ').lookup x
  | [], h => h (by simp)
  | (y, m) :: l, h => by
    simp only [List.cons_append, List.lookup]
    cases hb : x == y
    · exact lookup_append_congr l fun hl => h (by
        simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨by simpa using hb, hl⟩)
    · rfl

/-- Scopes alike under names bound alike, of the names `e` mentions but those. -/
theorem Agree.unders {ρ ρ' : Scope U} {e : Expr} (l : Scope U)
    (a : ∀ x, Mentions x e → x ∉ l.map (·.1) → ρ.lookup x = ρ'.lookup x) : Agree (l ++ ρ) (l ++ ρ') e :=
  fun x hx => lookup_append_congr l (a x hx)

/-- `denArgs` alike where the arguments mean alike, an operator's name is
looked up alike, and a `LAMBDA`'s body means alike of any arguments. -/
theorem denArgs_congr_lam {ρ ρ' : Scope U} : ∀ {args : List Expr}, (∀ a ∈ args, M.den ρ a = M.den ρ' a) →
    (∀ g, .name g ∈ args → ρ.lookup g = ρ'.lookup g) →
    (∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
      M.den (ps.zip (es.map .exp) ++ ρ) b = M.den (ps.zip (es.map .exp) ++ ρ') b) →
    M.denArgs ρ args = M.denArgs ρ' args
  | [], _, _, _ => by rw [denArgs, denArgs]
  | a :: args, hd, hl, hb => by
    have ih := denArgs_congr_lam (args := args) (fun b hb => hd b (.tail _ hb))
      (fun g hg => hl g (.tail _ hg)) (fun ps b hm => hb ps b (.tail _ hm))
    have e1 := hd a (.head _)
    cases a with
    | name g =>
      have := hl g (.head _)
      simp only [denArgs, this, ih, e1]
    | lambda ps b =>
      have := hb ps b (.head _)
      simp only [denArgs, ih, this]
    | _ => simp only [denArgs, ih, e1]

theorem denArgs_congr {ρ ρ' : Scope U} {args : List Expr} (hd : ∀ a ∈ args, M.den ρ a = M.den ρ' a)
    (hl : ∀ g, .name g ∈ args → ρ.lookup g = ρ'.lookup g) (hn : ∀ a ∈ args, ∀ ps b, a ≠ .lambda ps b) :
    M.denArgs ρ args = M.denArgs ρ' args :=
  denArgs_congr_lam hd hl fun ps b hm => absurd rfl (hn _ hm ps b)

theorem den_op_congr' {ρ ρ' : Scope U} {o : _root_.String} {args : List Expr} (ho : ρ.lookup o = ρ'.lookup o)
    (hl : ∀ g, .name g ∈ args → ρ.lookup g = ρ'.lookup g)
    (hd : ∀ e ∈ args, M.den ρ e = M.den ρ' e) (hn : ∀ e ∈ args, ∀ ps b, e ≠ .lambda ps b) :
    M.den ρ (.op o args) = M.den ρ' (.op o args) := by
  rw [den, den, ho, denArgs_congr hd hl hn, denList_eq, denList_eq, List.map_congr_left hd]

theorem den_op_congr_lam {ρ ρ' : Scope U} {o : _root_.String} {args : List Expr} (ho : ρ.lookup o = ρ'.lookup o)
    (hl : ∀ g, .name g ∈ args → ρ.lookup g = ρ'.lookup g) (hd : ∀ e ∈ args, M.den ρ e = M.den ρ' e)
    (hb : ∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
      M.den (ps.zip (es.map .exp) ++ ρ) b = M.den (ps.zip (es.map .exp) ++ ρ') b) :
    M.den ρ (.op o args) = M.den ρ' (.op o args) := by
  rw [den, den, ho, denArgs_congr_lam hd hl hb, denList_eq, denList_eq, List.map_congr_left hd]

theorem den_op_congr {ρ ρ' : Scope U} {o : _root_.String} {args : List Expr} (a : Agree ρ ρ' (.op o args))
    (hd : ∀ e ∈ args, M.den ρ e = M.den ρ' e) (hn : ∀ e ∈ args, ∀ ps b, e ≠ .lambda ps b) :
    M.den ρ (.op o args) = M.den ρ' (.op o args) :=
  den_op_congr' (a o .op) (fun g hg => a g (.arg hg .name)) hd hn

theorem den_op_congr1 {ρ ρ' : Scope U} {o : _root_.String} {x : Expr} (a : Agree ρ ρ' (.op o [x]))
    (hd : M.den ρ x = M.den ρ' x) (hn : ∀ ps b, x ≠ .lambda ps b) : M.den ρ (.op o [x]) = M.den ρ' (.op o [x]) :=
  den_op_congr a (fun e he => by simp only [List.mem_singleton] at he; subst he; exact hd)
    fun e he => by simp only [List.mem_singleton] at he; subst he; exact hn

theorem den_op_congr2 {ρ ρ' : Scope U} {o : _root_.String} {x y : Expr} (a : Agree ρ ρ' (.op o [x, y]))
    (hx : M.den ρ x = M.den ρ' x) (hy : M.den ρ y = M.den ρ' y) (nx : ∀ ps b, x ≠ .lambda ps b)
    (ny : ∀ ps b, y ≠ .lambda ps b) : M.den ρ (.op o [x, y]) = M.den ρ' (.op o [x, y]) :=
  den_op_congr a (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption)
    fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption

theorem den_op_congr3 {ρ ρ' : Scope U} {o : _root_.String} {x y z : Expr} (a : Agree ρ ρ' (.op o [x, y, z]))
    (hx : M.den ρ x = M.den ρ' x) (hy : M.den ρ y = M.den ρ' y) (hz : M.den ρ z = M.den ρ' z)
    (nx : ∀ ps b, x ≠ .lambda ps b) (ny : ∀ ps b, y ≠ .lambda ps b) (nz : ∀ ps b, z ≠ .lambda ps b) :
    M.den ρ (.op o [x, y, z]) = M.den ρ' (.op o [x, y, z]) :=
  den_op_congr a (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption

omit M in
/-- `f` only as `f[x - 1]`, and that only where `k`; neither `f` nor `x`
bound again, and `$self` only a recursive function's. -/
inductive PredOnly (f x : _root_.String) : Bool → Expr → Prop
  | bool {k} (b : Bool) : PredOnly f x k (.bool b)
  | int {k} (n : _root_.Int) : PredOnly f x k (.int n)
  | str {k} (s : _root_.String) : PredOnly f x k (.str s)
  | name {k y} : y ≠ f → y ≠ "$self" → PredOnly f x k (.name y)
  | pred : PredOnly f x true (.op "app" [.name f, .op "-" [.name x, .int 1]])
  | op {k o} {args : List Expr} : o ≠ f → o ≠ "$self" → (∀ a ∈ args, PredOnly f x k a) → PredOnly f x k (.op o args)
  | bind {k b y s body} : y ≠ f → y ≠ x → PredOnly f x k s → PredOnly f x k body → PredOnly f x k (.bind b y s body)
  | recfcn {k y g s body} : y ≠ f → y ≠ x → g ≠ f → g ≠ x → PredOnly f x k s → PredOnly f x k body →
      PredOnly f x k (.bind .recfcn y s (.letIn g [] (.name "$self") body))
  | letIn {k y} {ps : List _root_.String} {d body} : y ≠ f → y ≠ x → f ∉ ps → x ∉ ps → PredOnly f x k d →
      PredOnly f x k body → PredOnly f x k (.letIn y ps d body)
  | record {k} {fs : List (_root_.String × Expr)} : (∀ fe ∈ fs, PredOnly f x k fe.2) → PredOnly f x k (.record fs)
  | recordSet {k} {fs : List (_root_.String × Expr)} : (∀ fe ∈ fs, PredOnly f x k fe.2) →
      PredOnly f x k (.recordSet fs)
  | except {k g} {us : List (List Expr × Expr)} : "@" ≠ f → "@" ≠ x → PredOnly f x k g →
      (∀ q ∈ us, ∀ a ∈ q.1, PredOnly f x k a) → (∀ q ∈ us, PredOnly f x k q.2) → PredOnly f x k (.except g us)
  | case {k} {arms : List (Expr × Expr)} {other : Option Expr} : (∀ a ∈ arms, PredOnly f x k a.1) →
      (∀ a ∈ arms, PredOnly f x k a.2) → (∀ o ∈ other, PredOnly f x k o) → PredOnly f x k (.case arms other)
  | lambda {k} {ps : List _root_.String} {b} : f ∉ ps → x ∉ ps → PredOnly f x k b → PredOnly f x k (.lambda ps b)

omit M in
theorem lookup_zip_none {β : Type _} {z : _root_.String} : ∀ {ps : List _root_.String} {bs : List β},
    z ∉ ps → (ps.zip bs).lookup z = (none : Option β)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, b :: bs, hz => by
    simp only [List.zip_cons_cons, List.lookup]
    have : (z == p) = false := by simp only [beq_eq_false_iff_ne]; rintro rfl; exact hz (.head _)
    rw [this]; exact lookup_zip_none (bs := bs) (fun h => hz (.tail _ h))

end Ref.Spec.Model
