import Manyanlib.Ref.Spec.Correct
import Manyanlib.Ref.Spec.Types

/-!
# A well-typed expression has a value of its type

`HasTy K Γ e T` are the rules by which `e` has the type `T`, its names of
the types `Γ` gives them. `Need` says where TLA⁺ gives `e` a value of its
type: that each operator open somewhere is applied where it is defined,
but where the value does not matter, as in an operand of `/\`, which is
`TRUE` or `FALSE` of any values, or in the branch of an `IF` not taken.

`hasTy_sound`: where `Need` holds of `e : T` and its names have values in
their types, `e`'s value is in `T`. What no rule types is not covered.
-/
namespace Manyanlib.Ref.Spec

/-- The names of types. -/
abbrev Tys := List (String × Ty)

/-- The moment after `m`, as `e'` reads `e`. -/
def Moment.next {U : Type _} (m : Moment U) : Moment U := { m with cur := m.nxt, primed := true }

/-- The operators of values, by their operands' types: the rows of the
standard's table that take each operand once. -/
inductive OpTy : String → List Ty → Ty → Prop
  | not : OpTy "~" [.bool] .bool
  | and : OpTy "/\\" [.bool, .bool] .bool
  | or : OpTy "\\/" [.bool, .bool] .bool
  | imp : OpTy "=>" [.bool, .bool] .bool
  | iff : OpTy "<=>" [.bool, .bool] .bool
  | eq {a} : OpTy "=" [a, a] .bool
  | ne {a} : OpTy "#" [a, a] .bool
  | ite {a} : OpTy "IF" [.bool, a, a] a
  | mem {a} : OpTy "\\in" [a, .set a] .bool
  | notin {a} : OpTy "\\notin" [a, .set a] .bool
  | subseteq {a} : OpTy "\\subseteq" [.set a, .set a] .bool
  | cup {a} : OpTy "\\cup" [.set a, .set a] (.set a)
  | cap {a} : OpTy "\\cap" [.set a, .set a] (.set a)
  | diff {a} : OpTy "\\" [.set a, .set a] (.set a)
  | SUBSET {a} : OpTy "SUBSET" [.set a] (.set (.set a))
  | UNION {a} : OpTy "UNION" [.set (.set a)] (.set a)
  | funcs {a b} : OpTy "->" [.set a, .set b] (.set (.fcn a b))
  | app {a b} : OpTy "app" [.fcn a b, a] b
  | nth {a} : OpTy "app" [.seq a, .int] a
  | domFcn {a b} : OpTy "DOMAIN" [.fcn a b] (.set a)
  | domSeq {a} : OpTy "DOMAIN" [.seq a] (.set .int)
  | neg : OpTy "-." [.int] .int
  | add : OpTy "+" [.int, .int] .int
  | sub : OpTy "-" [.int, .int] .int
  | mul : OpTy "*" [.int, .int] .int
  | div : OpTy "\\div" [.int, .int] .int
  | mod : OpTy "%" [.int, .int] .int
  | lt : OpTy "<" [.int, .int] .bool
  | gt : OpTy ">" [.int, .int] .bool
  | le : OpTy "<=" [.int, .int] .bool
  | ge : OpTy ">=" [.int, .int] .bool
  | range : OpTy ".." [.int, .int] (.set .int)
  | Seq {a} : OpTy "Seq" [.set a] (.set (.seq a))
  | Len {a} : OpTy "Len" [.seq a] .int
  | one {a b} : OpTy ":>" [a, b] (.fcn a b)
  | extend {a b} : OpTy "@@" [.fcn a b, .fcn a b] (.fcn a b)
  | unchanged {a} : OpTy "UNCHANGED" [a] .bool
  | enabled : OpTy "ENABLED" [.bool] .bool
  | box {a} : OpTy "[A]_" [.bool, a] .bool
  | angle {a} : OpTy "<<A>>_" [.bool, a] .bool
  | concat {a} : OpTy "\\o" [.seq a, .seq a] (.seq a)
  | Append {a} : OpTy "Append" [.seq a, a] (.seq a)
  | Head {a} : OpTy "Head" [.seq a] a
  | Tail {a} : OpTy "Tail" [.seq a] (.seq a)
  | SubSeq {a} : OpTy "SubSeq" [.seq a, .int, .int] (.seq a)
  | IsFiniteSet {a} : OpTy "IsFiniteSet" [.set a] .bool
  | Cardinality {a} : OpTy "Cardinality" [.set a] .int
  | pow : OpTy "^" [.int, .int] .int
  | Assert : OpTy "Assert" [.bool, .str] .bool
  | Print {a b} : OpTy "Print" [a, b] b
  | PrintT {a} : OpTy "PrintT" [a] .bool
  | TLCEval {a} : OpTy "TLCEval" [a] a

/-- The constants of values. -/
inductive ConstTy : String → Ty → Prop
  | Nat : ConstTy "Nat" (.set .int)
  | Int : ConstTy "Int" (.set .int)
  | BOOLEAN : ConstTy "BOOLEAN" (.set .bool)
  | STRING : ConstTy "STRING" (.set .str)

/-- The names the rules read as TLA⁺'s, which no scope may bind. -/
def builtins : List String := "BOOLEAN" :: "$any" :: Model.reserved

mutual
/-- `e : T`, `K s C` saying that the literal `s` is one of the
uninterpreted type `C`. -/
inductive HasTy (K : String → String → Prop) : Tys → Expr → Ty → Prop
  | bool {Γ b} : HasTy K Γ (.bool b) .bool
  | int {Γ n} : HasTy K Γ (.int n) .int
  | str {Γ s} : (∀ c ∈ s.toList, c.toNat < 256) → HasTy K Γ (.str s) .str
  | strOf {Γ s C} : K s C → HasTy K Γ (.str s) (.var C)
  | name {Γ x T} : x ∉ builtins → Γ.lookup x = some T → HasTy K Γ (.name x) T
  | const {Γ x T} : ConstTy x T → HasTy K Γ (.name x) T
  | op {Γ o args Ts T} : OpTy o Ts T → HasTys K Γ args Ts → HasTy K Γ (.op o args) T
  | prime {Γ e T} : HasTy K Γ e T → HasTy K Γ (.op "'" [e]) T
  | enum {Γ args T} : HasTys K Γ args (args.map fun _ => T) → HasTy K Γ (.op "{}" args) (.set T)
  | tuple {Γ args Ts} : HasTys K Γ args Ts → HasTy K Γ (.op "<<>>" args) (.tuple Ts)
  | seq {Γ args T} : HasTys K Γ args (args.map fun _ => T) → HasTy K Γ (.op "<<>>" args) (.seq T)
  | times {Γ args Ts} : HasTys K Γ args (Ts.map .set) → HasTy K Γ (.op "\\X" args) (.set (.tuple Ts))
  | proj {Γ t Ts} {i : Nat} (hi : i < Ts.length) : HasTy K Γ t (.tuple Ts) →
      HasTy K Γ (.op "app" [t, .int (i + 1)]) Ts[i]
  | field {Γ r fs w k T} : (k, T) ∈ fs → HasTy K Γ r (.record fs w) → HasTy K Γ (.op "app" [r, .str k]) T
  | all {Γ x s T body} : x ∉ builtins → HasTy K Γ s (.set T) → HasTy K ((x, T) :: Γ) body .bool →
      HasTy K Γ (.bind .all x s body) .bool
  | ex {Γ x s T body} : x ∉ builtins → HasTy K Γ s (.set T) → HasTy K ((x, T) :: Γ) body .bool →
      HasTy K Γ (.bind .ex x s body) .bool
  | allAny {Γ x T body} : x ∉ builtins → HasTy K ((x, T) :: Γ) body .bool →
      HasTy K Γ (.bind .all x (.name "$any") body) .bool
  | exAny {Γ x T body} : x ∉ builtins → HasTy K ((x, T) :: Γ) body .bool →
      HasTy K Γ (.bind .ex x (.name "$any") body) .bool
  | choose {Γ x s T body} : x ∉ builtins → s ≠ .name "$any" → HasTy K Γ s (.set T) →
      HasTy K ((x, T) :: Γ) body .bool → HasTy K Γ (.bind .choose x s body) T
  | filter {Γ x s T body} : x ∉ builtins → HasTy K Γ s (.set T) → HasTy K ((x, T) :: Γ) body .bool →
      HasTy K Γ (.bind .filter x s body) (.set T)
  | map {Γ x s T R body} : x ∉ builtins → HasTy K Γ s (.set T) → HasTy K ((x, T) :: Γ) body R →
      HasTy K Γ (.bind .map x s body) (.set R)
  | fcn {Γ x s T R body} : x ∉ builtins → HasTy K Γ s (.set T) → HasTy K ((x, T) :: Γ) body R →
      HasTy K Γ (.bind .fcn x s body) (.fcn T R)
  | select {Γ x s T body} : x ∉ builtins → HasTy K Γ s (.seq T) → HasTy K ((x, T) :: Γ) body .bool →
      HasTy K Γ (.bind .select x s body) (.seq T)
  | except {Γ f us T} : HasTy K Γ f T → HasUpdates K Γ T us → HasTy K Γ (.except f us) T
  | domTuple {Γ t Ts} : HasTy K Γ t (.tuple Ts) → HasTy K Γ (.op "DOMAIN" [t]) (.set .int)
  | domRec {Γ r fs w} : (∀ f ∈ fs, ∀ c ∈ f.1.toList, c.toNat < 256) → HasTy K Γ r (.record fs w) →
      HasTy K Γ (.op "DOMAIN" [r]) (.set .str)
  | record {Γ fs Fs} : (Fs.map (·.1)).Nodup → HasFields K Γ fs Fs → HasTy K Γ (.record fs) (.record Fs none)
  | recordSet {Γ fs Fs} : HasFields K Γ fs (Fs.map fun f => (f.1, .set f.2)) →
      HasTy K Γ (.recordSet fs) (.set (.record Fs none))
  | case {Γ arms T} : HasArms K Γ arms T → HasTy K Γ (.case arms none) T
  | caseOther {Γ arms o T} : HasArms K Γ arms T → HasTy K Γ o T → HasTy K Γ (.case arms (some o)) T
  | letIn {Γ x d T body R} : x ∉ builtins → HasTy K Γ d T → HasTy K ((x, T) :: Γ) body R →
      HasTy K Γ (.letIn x [] d body) R

/-- Each of `args` has its type. -/
inductive HasTys (K : String → String → Prop) : Tys → List Expr → List Ty → Prop
  | nil {Γ} : HasTys K Γ [] []
  | cons {Γ e es T Ts} : HasTy K Γ e T → HasTys K Γ es Ts → HasTys K Γ (e :: es) (T :: Ts)

/-- Each field's expression has the field's type. -/
inductive HasFields (K : String → String → Prop) : Tys → List (String × Expr) → List (String × Ty) → Prop
  | nil {Γ} : HasFields K Γ [] []
  | cons {Γ k e fs T Fs} : HasTy K Γ e T → HasFields K Γ fs Fs → HasFields K Γ ((k, e) :: fs) ((k, T) :: Fs)

/-- Each arm's guard is a Boolean and its value of the type. -/
inductive HasArms (K : String → String → Prop) : Tys → List (Expr × Expr) → Ty → Prop
  | nil {Γ T} : HasArms K Γ [] T
  | cons {Γ p e as T} : HasTy K Γ p .bool → HasTy K Γ e T → HasArms K Γ as T → HasArms K Γ ((p, e) :: as) T

/-- `![k1]..[kn]` of a value of the first type is of the second. -/
inductive HasPath (K : String → String → Prop) : Tys → Ty → List Expr → Ty → Prop
  | nil {Γ T} : HasPath K Γ T [] T
  | fcn {Γ k p A B T} : HasTy K Γ k A → HasPath K Γ B p T → HasPath K Γ (.fcn A B) (k :: p) T
  | seq {Γ k p A T} : HasTy K Γ k .int → HasPath K Γ A p T → HasPath K Γ (.seq A) (k :: p) T
  | tuple {Γ p Ts T} {i : Nat} (hi : i < Ts.length) : HasPath K Γ Ts[i] p T →
      HasPath K Γ (.tuple Ts) (.int (i + 1) :: p) T
  | record {Γ k p fs w A T} : (fs.map (·.1)).Nodup → (k, A) ∈ fs → HasPath K Γ A p T →
      HasPath K Γ (.record fs w) (.str k :: p) T

/-- Each update of a value of the type: `@` and the new value of the type
at its path. -/
inductive HasUpdates (K : String → String → Prop) : Tys → Ty → List (List Expr × Expr) → Prop
  | nil {Γ T} : HasUpdates K Γ T []
  | cons {Γ T p S e us} : HasPath K Γ T p S → HasTy K (("@", S) :: Γ) e S → HasUpdates K Γ T us →
      HasUpdates K Γ T ((p, e) :: us)
end

namespace Model
variable {U : Type _}

/-- Where a value is in its type: a condition of a moment. -/
abbrev Cond (U : Type _) := Moment U → Prop

/-- The operators whose value is `TRUE` or `FALSE` of any operands. -/
def boolOps : List _root_.String :=
  ["~", "/\\", "\\/", "=>", "<=>", "=", "#", "\\in", "\\notin", "\\subseteq", "<", ">", "UNCHANGED", "ENABLED",
   "[A]_", "<<A>>_", "PrintT", "IsFiniteSet"]

/-- What operator `o` needs of its operands, each its meaning and what it
needs itself. -/
def needOp (M : Model U) (o : _root_.String) (as : List (Exp U × Cond U)) : Cond U := fun m =>
  match o, as with
  | "'", [a] => m.primed = false ∧ a.2 m.next
  | "IF", [p, a, b] => (M.holds (p.1 m) → a.2 m) ∧ (¬ M.holds (p.1 m) → b.2 m)
  | "app", [f, a] => f.2 m ∧ a.2 m ∧ M.In (a.1 m) (M.DOMAIN (f.1 m))
  | "\\div", [a, b] => a.2 m ∧ b.2 m ∧ M.holds (M.less (M.ofInt 0) (b.1 m))
  | "%", [a, b] => a.2 m ∧ b.2 m ∧ M.holds (M.less (M.ofInt 0) (b.1 m))
  | "Head", [s] => s.2 m ∧ s.1 m ≠ M.tuple []
  | "Tail", [s] => s.2 m ∧ s.1 m ≠ M.tuple []
  | "SubSeq", [s, a, b] => s.2 m ∧ a.2 m ∧ b.2 m ∧ (M.holds (M.leq (a.1 m) (b.1 m)) →
      M.holds (M.leq (M.ofInt 1) (a.1 m)) ∧ M.holds (M.leq (b.1 m) (M.Len (s.1 m))))
  | "Cardinality", [s] => M.holds (M.isFiniteOf (s.1 m))
  | "^", [a, b] => a.2 m ∧ b.2 m ∧ (M.holds (M.less (M.ofInt 0) (b.1 m)) ∨
      (b.1 m = M.ofInt 0 ∧ a.1 m ≠ M.ofInt 0) ∨ a.1 m = M.ofInt 1 ∨ a.1 m = M.ofInt (-1))
  | "Assert", [p, _] => M.holds (p.1 m)
  | "Print", [_, v] => v.2 m
  | "..", _ => True
  | o, as => o ∈ boolOps ∨ ∀ a ∈ as, a.2 m

/-- What the update of `v` at a path needs, `c` of what is there; nothing
of a path that leads nowhere, which changes nothing. -/
def needPath (M : Model U) (v : U) : List U → (U → Prop) → Prop
  | [], c => c v
  | k :: p, c => M.In k (M.DOMAIN v) → needPath M (M.fapply v k) p c

/-- What the updates of `v` need, each of what those before it left. -/
def needUpdates (M : Model U) (m : Moment U) : U → List (List (Exp U) × (U → Exp U) × (U → Cond U)) → Prop
  | _, [] => True
  | v, (p, e, c) :: us => needPath M v (p.map (· m)) (c · m) ∧
      needUpdates M m (M.update v (p.map (· m)) (e · m)) us

mutual
/-- Where `e`'s value is in its type, `ρ` its scope and `σ` what the names
a `LET` defines need. `False` of a form no rule types. -/
noncomputable def Need (M : Model U) (ρ : Scope U) (σ : List (_root_.String × Cond U)) : Expr → Cond U
  | .bool _ | .int _ | .str _ => fun _ => True
  | .name x => (σ.lookup x).getD fun _ => True
  | .op o args => M.needOp o (Needs M ρ σ args)
  | .bind b x s body => fun m =>
    let S := M.den ρ s m
    let B (u : U) := Need M ((x, .exp fun _ => u) :: ρ) ((x, fun _ => True) :: σ) body m
    match b with
    | .all | .ex => True
    | .choose => Need M ρ σ s m ∧ M.holds (M.bEx S fun u => M.den ((x, .exp fun _ => u) :: ρ) body m)
    | .filter | .select => Need M ρ σ s m
    | .map | .fcn => Need M ρ σ s m ∧ ∀ u, M.In u S → B u
    | .recfcn => False
  | .except f us => fun m => Need M ρ σ f m ∧ M.needUpdates m (M.den ρ f m) (NeedUpdates M ρ σ us)
  | .letIn x [] d body => Need M ((x, .exp (M.den ρ d)) :: ρ) ((x, Need M ρ σ d) :: σ) body
  | .record fs | .recordSet fs => fun m => ∀ c ∈ NeedFields M ρ σ fs, c m
  | .case arms none => fun m => (∃ a ∈ NeedArms M ρ σ arms, M.holds (a.1 m)) ∧
      ∀ a ∈ NeedArms M ρ σ arms, M.holds (a.1 m) → a.2 m
  | .case arms (some o) => fun m => (∀ a ∈ NeedArms M ρ σ arms, M.holds (a.1 m) → a.2 m) ∧
      ((∀ a ∈ NeedArms M ρ σ arms, ¬ M.holds (a.1 m)) → Need M ρ σ o m)
  | .letIn .. | .lambda .. => fun _ => False
  termination_by structural e => e

/-- Each expression's meaning and what it needs. -/
noncomputable def Needs (M : Model U) (ρ : Scope U) (σ : List (_root_.String × Cond U)) :
    List Expr → List (Exp U × Cond U)
  | [] => []
  | e :: es => (M.den ρ e, Need M ρ σ e) :: Needs M ρ σ es
  termination_by structural es => es

/-- What each field's expression needs. -/
noncomputable def NeedFields (M : Model U) (ρ : Scope U) (σ : List (_root_.String × Cond U)) :
    List (_root_.String × Expr) → List (Cond U)
  | [] => []
  | (_, e) :: fs => Need M ρ σ e :: NeedFields M ρ σ fs
  termination_by structural fs => fs

/-- Each arm's guard, and what its value needs. -/
noncomputable def NeedArms (M : Model U) (ρ : Scope U) (σ : List (_root_.String × Cond U)) :
    List (Expr × Expr) → List (Exp U × Cond U)
  | [] => []
  | (p, e) :: as => (M.den ρ p, Need M ρ σ e) :: NeedArms M ρ σ as
  termination_by structural as => as

/-- Each update's path, and its value of `@` and what that needs. -/
noncomputable def NeedUpdates (M : Model U) (ρ : Scope U) (σ : List (_root_.String × Cond U)) :
    List (List Expr × Expr) → List (List (Exp U) × (U → Exp U) × (U → Cond U))
  | [] => []
  | (p, e) :: us => (M.denList ρ p, (fun old => M.den (("@", .exp fun _ => old) :: ρ) e),
      fun old => Need M (("@", .exp fun _ => old) :: ρ) (("@", fun _ => True) :: σ) e) :: NeedUpdates M ρ σ us
  termination_by structural us => us
end

theorem Needs_eq (M : Model U) (ρ : Scope U) (σ) : ∀ es, Needs M ρ σ es = es.map fun e => (M.den ρ e, Need M ρ σ e)
  | [] => rfl
  | e :: es => by rw [Needs, List.map_cons, Needs_eq M ρ σ es]

theorem NeedFields_eq (M : Model U) (ρ : Scope U) (σ) : ∀ fs, NeedFields M ρ σ fs = fs.map fun f => Need M ρ σ f.2
  | [] => rfl
  | (_, e) :: fs => by rw [NeedFields, List.map_cons, NeedFields_eq M ρ σ fs]

theorem NeedArms_eq (M : Model U) (ρ : Scope U) (σ) :
    ∀ as, NeedArms M ρ σ as = as.map fun a => (M.den ρ a.1, Need M ρ σ a.2)
  | [] => rfl
  | (p, e) :: as => by rw [NeedArms, List.map_cons, NeedArms_eq M ρ σ as]

theorem Needs_fst (M : Model U) (ρ : Scope U) (σ) : ∀ es, (Needs M ρ σ es).map (·.1) = es.map (M.den ρ)
  | [] => rfl
  | e :: es => by rw [Needs, List.map_cons, Needs_fst M ρ σ es]; rfl

/-- Each name of `Γ` has its value in its type at `m`, where it needs
nothing more. -/
def InTysAt (M : Model U) (ν : Assign U) (Γ : Tys) (ρ : Scope U) (σ : List (_root_.String × Cond U)) (m : Moment U) : Prop :=
  ∀ x T, Γ.lookup x = some T → M.Need ρ σ (.name x) m → M.In (M.den ρ (.name x) m) (T.den M ν)

/-- At `m` and, before a prime, at the next moment. -/
def InTys (M : Model U) (ν : Assign U) (Γ : Tys) (ρ : Scope U) (σ : List (_root_.String × Cond U)) (m : Moment U) : Prop :=
  M.InTysAt ν Γ ρ σ m ∧ (m.primed = false → M.InTysAt ν Γ ρ σ m.next)

/-- `ρ` gives TLA⁺'s names no meaning but the standard modules', and
other names values, not operators. -/
def Std (M : Model U) (ρ : Scope U) : Prop :=
  (∀ o ∈ builtins, ρ.lookup o = M.preludeScope.lookup o) ∧ ∀ x ∉ builtins, ∀ f, ρ.lookup x ≠ some (.op f)

/-- Each operand's value in its type where it needs nothing more. -/
def ArgsOk (M : Model U) (ν : Assign U) (m : Moment U) : List (Exp U × Cond U) → List Ty → Prop
  | [], [] => True
  | a :: as, T :: Ts => (a.2 m → M.In (a.1 m) (T.den M ν)) ∧ ArgsOk M ν m as Ts
  | _, _ => False

theorem ArgsOk.at {M : Model U} {ν : Assign U} {m : Moment U} : ∀ {as : List (Exp U × Cond U)} {Ts : List Ty},
    M.ArgsOk ν m as Ts → as.length = Ts.length ∧
      ∀ i (h1 : i < as.length) (h2 : i < Ts.length), as[i].2 m → M.In (as[i].1 m) (Ts[i].den M ν)
  | [], [], _ => ⟨rfl, fun i h1 => absurd h1 (by simp)⟩
  | a :: as, T :: Ts, ⟨ha, h⟩ => by
    obtain ⟨hl, hg⟩ := ArgsOk.at h
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact ha
    | succ i => exact hg i (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem ArgsOk.get {M : Model U} {ν : Assign U} {m : Moment U} {as : List (Exp U × Cond U)} {Ts : List Ty}
    (h : M.ArgsOk ν m as Ts) (n : ∀ a ∈ as, a.2 m) : as.length = Ts.length ∧
      ∀ i (h1 : i < as.length) (h2 : i < Ts.length), M.In (as[i].1 m) (Ts[i].den M ν) :=
  ⟨h.at.1, fun i h1 h2 => h.at.2 i h1 h2 (n _ (List.getElem_mem h1))⟩

/-- Each field's value in its type where it needs nothing more. -/
def FieldsOk (M : Model U) (ν : Assign U) (ρ : Scope U) (σ : List (_root_.String × Cond U)) (m : Moment U)
    (fs : List (_root_.String × Expr)) (Fs : List (_root_.String × Ty)) : Prop :=
  fs.map (·.1) = Fs.map (·.1) ∧ ∀ i (h1 : i < fs.length) (h2 : i < Fs.length),
    M.Need ρ σ fs[i].2 m → M.In (M.den ρ fs[i].2 m) (Fs[i].2.den M ν)

theorem std_cons {M : Model U} {ρ : Scope U} {x : _root_.String} {e : Exp U} (hx : x ∉ builtins) (s : M.Std ρ) :
    M.Std ((x, .exp e) :: ρ) := by
  refine ⟨fun o ho => ?_, fun y hy f => ?_⟩
  · have : (o == x) = false := beq_eq_false_iff_ne.2 fun e => hx (e ▸ ho)
    simp only [List.lookup, this]; exact s.1 o ho
  · by_cases e' : y = x
    · subst e'; simp [List.lookup]
    · have : (y == x) = false := beq_eq_false_iff_ne.2 e'
      simp only [List.lookup, this]; exact s.2 y hy f

/-- The standard modules' scope is one `hasTy_sound` is of. -/
theorem std_prelude (M : Model U) : M.Std M.preludeScope :=
  ⟨fun _ _ => rfl, fun x hx f => by
    rw [preludeScope_none fun hp => hx (by simp only [builtins, reserved]; simp [hp])]; simp⟩

/-- A name bound to a meaning that is in its type where `c` holds. -/
theorem inTys_cons_at {M : Model U} {ν : Assign U} {Γ : Tys} {ρ : Scope U} {σ} {m : Moment U} {x : _root_.String} {T : Ty}
    {e : Exp U} {c : Cond U} (he : c m → M.In (e m) (T.den M ν)) (f : M.InTysAt ν Γ ρ σ m) :
    M.InTysAt ν ((x, T) :: Γ) ((x, .exp e) :: ρ) ((x, c) :: σ) m := fun y S hy n => by
  by_cases e' : y = x
  · subst e'
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hy; subst hy
    simp only [Need, List.lookup, beq_self_eq_true, Option.getD_some] at n
    simp only [den, List.lookup, beq_self_eq_true]; exact he n
  · have : (y == x) = false := beq_eq_false_iff_ne.2 e'
    simp only [List.lookup, this] at hy
    have := f y S hy (by simpa only [Need, List.lookup, this] using n)
    simpa only [den, List.lookup, ‹(y == x) = false›] using this

/-- A bound variable: one value at each moment. -/
theorem inTys_bind {M : Model U} {ν : Assign U} {Γ : Tys} {ρ : Scope U} {σ} {m : Moment U} {x : _root_.String} {T : Ty}
    {u : U} (hu : M.In u (T.den M ν)) (f : M.InTys ν Γ ρ σ m) :
    M.InTys ν ((x, T) :: Γ) ((x, .exp fun _ => u) :: ρ) ((x, fun _ => True) :: σ) m :=
  ⟨inTys_cons_at (fun _ => hu) f.1, fun hp => inTys_cons_at (fun _ => hu) (f.2 hp)⟩

theorem inTys_nil {M : Model U} {ν : Assign U} {ρ : Scope U} {σ} {m : Moment U} : M.InTys ν [] ρ σ m :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem lookup_std {M : Model U} {ρ : Scope U} (s : M.Std ρ) {o : _root_.String} (ho : o ∈ builtins)
    (hp : o ∉ prelude.map (·.1)) : ρ.lookup o = none := by rw [s.1 o ho, preludeScope_none hp]

/-- An operator of TLAPS, applied. -/
theorem den_prim {M : Model U} {ρ : Scope U} {σ} (s : M.Std ρ) {o : _root_.String} (ho : o ∈ builtins)
    (hp : o ∉ prelude.map (·.1)) (args : List Expr) :
    M.den ρ (.op o args) = M.prim o ((M.Needs ρ σ args).map (·.1)) := by
  rw [den, lookup_std s ho hp, Needs_fst]; simp only [denList_eq]

section
variable {M : Model U} (h : M.Axioms)
include h

theorem ty_nat_set : M.In M.Nat (M.SUBSET M.Int) := (in_set h).2 fun _ hx => Nat_sub_Int h hx

theorem ty_self (S : U) : M.In S (M.SUBSET S) := (in_set h).2 fun _ hx => hx

/-- A string literal is in `STRING`, its characters those a byte codes. -/
theorem ty_str {s : _root_.String} (hs : ∀ c ∈ s.toList, c.toNat < 256) : M.In (M.str s) M.String := by
  have nib : ∀ n < 16, M.In (M.numeral n) M.Nibble := fun n hn =>
    (holds_mem_enum h).2 (List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩)
  unfold str String
  refine ty_tuple_seq h fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  have hc := hs c hc
  unfold Char In
  refine (holds_mem_setOfAll h).2 ⟨M.tuple [M.numeral (c.toNat / 16), M.numeral (c.toNat % 16)], ?_, ?_⟩
  · refine ty_tuple h rfl fun i h1 h2 => ?_
    match i, h1 with
    | 0, _ => exact nib _ (by omega)
    | 1, _ => exact nib _ (by omega)
  · have a1 := seqOf_apply h (l := [M.numeral (c.toNat / 16), M.numeral (c.toNat % 16)]) (i := 0) (by simp)
    have a2 := seqOf_apply h (l := [M.numeral (c.toNat / 16), M.numeral (c.toNat % 16)]) (i := 1) (by simp)
    have e1 : M.ofInt (((0 : _root_.Nat) : _root_.Int) + 1) = M.one := (one_eq h).symm
    have e2 : M.ofInt (((1 : _root_.Nat) : _root_.Int) + 1) = M.numeral 2 := rfl
    rw [e1] at a1; rw [e2] at a2
    rw [tuple_eq h, a1, a2]; rfl

theorem ty_const {x : _root_.String} {T : Ty} (ν : Assign U) (c : ConstTy x T) (m : Moment U) :
    M.In (M.free x m) (T.den M ν) := by
  cases c
  · exact ty_nat_set h
  · exact ty_self h _
  · exact ty_self h _
  · exact ty_self h _

/-- `a:> b`. -/
theorem ty_oneArg {a b A B : U} (ha : M.In a A) (hb : M.In b B) : M.In (M.oneArg a b) (M.pfun A B) :=
  ty_Fcn h ((in_set h).2 fun x hx => by
    rcases (holds_mem_addElt h).1 hx with rfl | hx
    · exact ha
    · exact absurd hx (not_mem_empty h _)) fun _ _ => hb

theorem ty_extend {f g A B : U} (hf : M.In f (M.pfun A B)) (hg : M.In g (M.pfun A B)) : M.In (M.extend f g) (M.pfun A B) := by
  obtain ⟨-, f2, f3⟩ := (in_pfun h).1 hf
  obtain ⟨-, g2, g3⟩ := (in_pfun h).1 hg
  refine ty_Fcn h ((in_set h).2 fun x hx => ((holds_mem_union h).1 hx).elim (f2 x) (g2 x)) fun x hx => ?_
  exact ty_cond (f3 x) fun hn => g3 x (((holds_mem_union h).1 hx).resolve_left hn)

theorem ty_Seq {A S : U} (hA : M.In A (M.SUBSET S)) : M.In (M.Seq A) (M.SUBSET (M.Seq S)) :=
  (in_set h).2 fun s hs => by
    obtain ⟨l, rfl, hl⟩ := (in_seq h).1 hs
    exact (in_seq h).2 ⟨l, rfl, fun x hx => (in_set h).1 hA x (hl x hx)⟩

theorem ty_subset (A B : U) : M.In (M.subset A B) (M.enum [M.TRUE, M.FALSE]) := ty_All h _

/-- An operator of `OpTy`, of operands in their types where `needOp` holds. -/
theorem op_sound {ν : Assign U} {o : _root_.String} {Ts : List Ty} {T : Ty} (t : OpTy o Ts T) {m : Moment U}
    {as : List (Exp U × Cond U)} (ha : M.ArgsOk ν m as Ts) (n : M.needOp o as m)
    (hp : o ∉ prelude.map (·.1)) : M.In (M.prim o (as.map (·.1)) m) (T.den M ν) := by
  cases t
  all_goals first | exact absurd (by decide) hp | skip
  all_goals rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, as⟩⟩⟩⟩ <;> try exact ha.elim
  all_goals try exact ha.2.elim
  all_goals try exact ha.2.2.elim
  all_goals try exact ha.2.2.2.elim
  case not => exact ty_not h _
  case and => exact ty_conj h _ _
  case or => exact ty_disj h _ _
  case imp => exact ty_imp h _ _
  case iff => exact ty_iff h _ _
  case eq => exact ty_eq h _ _
  case ne => exact ty_not h _
  case ite => exact ty_cond (fun e => ha.2.1 (n.1 e)) fun e => ha.2.2.1 (n.2 e)
  case mem => exact ty_mem h _ _
  case notin => exact ty_not h _
  case subseteq => exact ty_subset h _ _
  case app => exact ty_fapply h (ha.1 n.1) n.2.2
  case nth => exact ty_seq_fapply h (ha.1 n.1) n.2.2
  case div => exact ty_div h (ha.1 n.1) (ha.2.1 n.2.1) n.2.2
  case mod => exact ty_mod h (ha.1 n.1) (ha.2.1 n.2.1) n.2.2
  case lt => exact ty_less h _ _
  case gt => exact ty_less h _ _
  case range => exact ty_intvl h _ _
  case unchanged => exact ty_eq h _ _
  case enabled =>
    show M.In (M.ofProp _) _
    unfold ofProp; split
    · exact ty_true h
    · exact ty_false h
  case box => exact ty_disj h _ _
  case angle => exact ty_conj h _ _
  all_goals
    replace n := Or.resolve_left n (by decide)
    have a1 := ha.1 (n a (by simp))
    try have a2 := ha.2.1 (n b (by simp))
  case cup => exact ty_union h a1 a2
  case cap => exact ty_inter h _ a1
  case diff => exact ty_setminus h _ a1
  case SUBSET => exact ty_SUBSET h a1
  case UNION => exact ty_UNION h a1
  case funcs => exact ty_FuncSet h a1 a2
  case domFcn => exact ty_DOMAIN h a1
  case domSeq => exact ty_DOMAIN h (seq_sub_pfun h a1)
  case neg => exact ty_uminus h a1
  case add => exact ty_addint h a1 a2
  case sub => exact ty_subint h a1 a2
  case mul => exact ty_multint h a1 a2
  case le => exact ty_leq h a1 a2
  case ge => exact ty_leq h a2 a1
  case Seq => exact ty_Seq h a1
  case Len => exact ty_Len h a1
  case one => exact ty_oneArg h a1 a2
  case extend => exact ty_extend h a1 a2

omit h in
/-- Operands that are values, not operators. -/
theorem denArgs_vals {ρ : Scope U} : ∀ {args : List Expr}, (∀ a ∈ args, (∀ ps b, a ≠ .lambda ps b) ∧
    ∀ g, a = .name g → ∀ f, ρ.lookup g ≠ some (.op f)) → M.denArgs ρ args = args.map fun a => .exp (M.den ρ a)
  | [], _ => by rw [denArgs]; rfl
  | a :: args, ha => by
    have h1 := ha a (.head _)
    have ih := denArgs_vals fun b hb => ha b (.tail _ hb)
    rw [List.map_cons, ← ih]
    cases a with
    | lambda ps b => exact absurd rfl (h1.1 ps b)
    | name g =>
      simp only [denArgs]
      split
      · next hl => exact absurd hl (h1.2 g rfl _)
      · rfl
    | _ => simp only [denArgs]

omit h in
/-- A typed expression is a value, not an operator. -/
theorem hasTy_val {K} {Γ : Tys} {ρ : Scope U} (s : M.Std ρ) {e : Expr} {T : Ty} (t : HasTy K Γ e T) :
    (∀ ps b, e ≠ .lambda ps b) ∧ ∀ g, e = .name g → ∀ f, ρ.lookup g ≠ some (.op f) := by
  constructor
  · rintro ps b rfl; cases t
  rintro g rfl f
  cases t with
  | name hx _ => exact s.2 _ hx f
  | const c => cases c <;> (rw [lookup_std s (by decide) (by decide)]; simp)

omit h in
theorem hasTys_val {K} {Γ : Tys} {ρ : Scope U} (s : M.Std ρ) : ∀ {es : List Expr} {Ts : List Ty}, HasTys K Γ es Ts →
    ∀ a ∈ es, (∀ ps b, a ≠ .lambda ps b) ∧ ∀ g, a = .name g → ∀ f, ρ.lookup g ≠ some (.op f)
  | _, _, .nil, _, ha => absurd ha (by simp)
  | _, _, .cons t ts, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hasTy_val s t
    · exact hasTys_val s ts a ha

/-- A standard module's operator of `OpTy`, of operands in their types
where `needOp` holds. -/
theorem pre_sound {ν : Assign U} {o : _root_.String} {Ts : List Ty} {T : Ty} (t : OpTy o Ts T) {m : Moment U}
    {as : List (Exp U × Cond U)} (ha : M.ArgsOk ν m as Ts) (n : M.needOp o as m)
    (hp : o ∈ prelude.map (·.1)) : (o, as.length) ∈ preOps ∧ M.In (M.preludeOp o (as.map (·.1 m))) (T.den M ν) := by
  cases t
  all_goals first | exact absurd hp (by decide) | skip
  all_goals rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, as⟩⟩⟩⟩ <;> try exact ha.elim
  all_goals try exact ha.2.elim
  all_goals try exact ha.2.2.elim
  all_goals try exact ha.2.2.2.elim
  all_goals refine ⟨by simp [preOps], ?_⟩
  case Head => exact ty_Head h (ha.1 n.1) n.2
  case Tail => exact ty_Tail h (ha.1 n.1) n.2
  case SubSeq => exact ty_subseq h (ha.1 n.1) (ha.2.1 n.2.1) (ha.2.2.1 n.2.2.1) n.2.2.2
  case IsFiniteSet => exact ty_eq h _ _
  case Cardinality => exact ty_card h n
  case pow => exact ty_pow h (ha.1 n.1) (ha.2.1 n.2.1) n.2.2
  case Assert =>
    show M.In (M.cond (M.eq _ M.TRUE) _ _) _
    rw [cond_pos (holds_eq.2 n)]; exact ty_true h
  case Print => exact ha.2.1 n
  case PrintT => exact ty_true h
  all_goals
    replace n := Or.resolve_left n (by decide)
    have a1 := ha.1 (n a (by simp))
    try have a2 := ha.2.1 (n b (by simp))
  case concat => exact ty_concat h a1 a2
  case Append => exact ty_Append h a1 a2
  case TLCEval => exact a1

omit h in
theorem opTy_builtin {o : _root_.String} {Ts : List Ty} {T : Ty} (t : OpTy o Ts T) : o ∈ builtins := by
  cases t <;> decide

omit h in
theorem InTys.next {ν : Assign U} {Γ : Tys} {ρ : Scope U} {σ} {m : Moment U} (f : M.InTys ν Γ ρ σ m)
    (hp : m.primed = false) : M.InTys ν Γ ρ σ m.next :=
  ⟨f.2 hp, fun h => by cases h⟩

omit h in
theorem mem_withRow {ν : Assign U} {fs : List (_root_.String × U)} {r : Option _root_.String} {f} (hf : f ∈ fs) :
    f ∈ withRow ν fs r := by
  cases r with
  | none => exact hf
  | some r => exact List.mem_append_left _ hf

/-- `r.k` of a record type's field `k`. -/
theorem ty_get {fs : List (_root_.String × U)} {k : _root_.String} {S r : U} (hk : (k, S) ∈ fs) (hr : M.In r (M.recs fs)) :
    M.In (M.fapply r (M.str k)) S := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hk
  have := ty_field h (by simp) hr (i := i) (by simpa using hi) (by simpa using hi)
  simpa [e] using this

omit h in
theorem withRow_nodup {ν : Assign U} (hν : ν.Ok) {fs : List (_root_.String × U)} (hd : (fs.map (·.1)).Nodup)
    (r : Option _root_.String) : ((withRow ν fs r).map (·.1)).Nodup := by
  cases r with
  | none => exact hd
  | some r =>
    unfold withRow
    rw [List.map_append]
    refine List.nodup_append.2 ⟨hd, ((List.filter_sublist).map _).nodup (hν r).1, fun a ha b hb e => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hb
    have := (List.mem_filter.1 hf).2
    subst e; simp at this ha; obtain ⟨u, hu⟩ := ha; exact this _ hu

omit h in
theorem withRow_ascii {ν : Assign U} (hν : ν.Ok) {fs : List (_root_.String × U)}
    (hs : ∀ f ∈ fs, ∀ c ∈ f.1.toList, c.toNat < 256) (r : Option _root_.String) :
    ∀ f ∈ withRow ν fs r, ∀ c ∈ f.1.toList, c.toNat < 256 := by
  cases r with
  | none => exact hs
  | some r => exact fun f hf => (List.mem_append.1 hf).elim (hs f) fun hf => (hν r).2 f (List.mem_filter.1 hf).1

/-- An update at a typed path: of its type where the new value is of the
path's. -/
theorem hasPath_sound {K} {ν : Assign U} (hν : ν.Ok) {Γ : Tys} {T S : Ty} : ∀ {p : List Expr}, HasPath K Γ T p S →
    ∀ {ρ : Scope U} {m : Moment U} {v : U} {e : U → U} {c : U → Prop}, M.In v (T.den M ν) →
    M.needPath v ((M.denList ρ p).map (· m)) c → (∀ w, M.In w (S.den M ν) → c w → M.In (e w) (S.den M ν)) →
    M.In (M.update v ((M.denList ρ p).map (· m)) e) (T.den M ν)
  | _, .nil, _, _, _, _, _, hv, n, he => he _ hv n
  | _, .fcn _ t, _, _, _, _, _, hv, n, he =>
    ty_except h hv fun hk => hasPath_sound hν t (ty_fapply h hv hk) (n hk) he
  | _, .seq _ t, _, _, _, _, _, hv, n, he =>
    ty_except_seq h hv fun hk => hasPath_sound hν t (ty_seq_fapply h hv hk) (n hk) he
  | _, .tuple (Ts := Ts) (i := i) hi t, ρ, m, v, _, _, hv, n, he => by
    replace hv : M.In v (M.Product (M.tuple (Ty.dens M ν _))) := hv
    rw [Ty.dens_eq] at hv
    have hk : M.In (M.ofInt (i + 1)) (M.DOMAIN v) := by
      rw [((holds_mem_Product h).1 hv).2.1]; exact (holds_mem_seqDom h).2 ⟨i, by simpa using hi, rfl⟩
    have hp := ty_proj h hv (i := i) (by simpa using hi)
    simp only [List.getElem_map] at hp
    have hu := hasPath_sound hν t hp (n hk) he
    show M.In _ (M.Product (M.tuple (Ty.dens M ν _)))
    rw [Ty.dens_eq]
    refine ty_except_tuple h hv (by simpa using hi) ?_
    simp only [List.getElem_map]; exact hu
  | _, .record (fs := fs) (w := w) (k := k) (A := A) hd hk t, ρ, m, v, _, _, hv, n, he => by
    replace hv : M.In v (M.recs (withRow ν (Ty.denFields M ν fs) w)) := hv
    have hm : (k, A.den M ν) ∈ withRow ν (Ty.denFields M ν fs) w :=
      mem_withRow (by rw [Ty.denFields_eq]; exact List.mem_map.2 ⟨_, hk, rfl⟩)
    have hkd : M.In (M.str k) (M.DOMAIN v) := by
      rw [((holds_mem_EnumFuncSet h (by simp)).1 hv).2.1]
      exact (holds_mem_enum h).2 (List.mem_map.2 ⟨_, hm, rfl⟩)
    exact ty_except_rec h hv (withRow_nodup hν (by rw [Ty.denFields_eq, List.map_map]; exact hd) w) hm
      (hasPath_sound hν t (ty_get h hm hv) (n hkd) he)

set_option maxHeartbeats 1000000 in
mutual
/-- **Soundness.** `e : T`, its names' values in their types: where `Need`
holds of `e`, its value is in `T`. -/
theorem hasTy_sound {K : _root_.String → _root_.String → Prop} {ν : Assign U}
    (hν : ν.Ok) (hK : ∀ s C, K s C → M.In (M.str s) (ν.ty C)) {Γ : Tys} {e : Expr} {T : Ty} (t : HasTy K Γ e T) {ρ : Scope U} {σ}
    (s : M.Std ρ) {m : Moment U} (f : M.InTys ν Γ ρ σ m) (n : M.Need ρ σ e m) : M.In (M.den ρ e m) (T.den M ν) := by
  cases t with
  | bool => rename_i b; cases b
            · exact ty_false h
            · exact ty_true h
  | int => exact ty_ofInt h _
  | str hs => exact ty_str h hs
  | strOf hs => exact hK _ _ hs
  | name hx hl => exact f.1 _ _ hl n
  | @const _ x _ c =>
    have hb : M.den ρ (.name x) = M.free x := by
      rw [den, lookup_std s (by cases c <;> decide) (by cases c <;> decide)]
    rw [hb]; exact ty_const h ν c m
  | @op _ o args Ts _ ot ts =>
    have ha := hasTys_sound hν hK ts s f
    have n : M.needOp o (M.Needs ρ σ args) m := n
    by_cases hp : o ∈ prelude.map (·.1)
    · obtain ⟨ho, hv⟩ := pre_sound h ot ha n hp
      have hlen : (M.Needs ρ σ args).length = args.length := by
        rw [← List.length_map (f := (·.1)), Needs_fst, List.length_map]
      rw [hlen] at ho
      obtain ⟨ps, ρ₀, d, hl, hd⟩ := preludeScope_pre (M := M) ho
      have e1 : M.den ρ (.op o args) m = M.preludeOp o ((M.Needs ρ σ args).map (·.1 m)) := by
        rw [den, s.1 _ (opTy_builtin ot), hl]; simp only
        rw [denArgs_vals (hasTys_val s ts), show args.map (fun a => Arg.exp (M.den ρ a)) = (args.map (M.den ρ)).map .exp by
          rw [List.map_map]; rfl, hd _ m (by simp), ← Needs_fst M ρ σ, List.map_map]; rfl
      rw [e1]; exact hv
    · rw [den_prim (σ := σ) s (opTy_builtin ot) hp]; exact op_sound h ot ha n hp
  | prime t =>
    have n : m.primed = false ∧ M.Need ρ σ _ m.next := n
    have := hasTy_sound hν hK t s (f.next n.1) n.2
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    show M.In (M.prime _ m) _
    unfold prime; rw [n.1]; exact this
  | enum ts =>
    have n := Or.resolve_left (show _ ∨ _ from n) (by decide)
    obtain ⟨hl, hg⟩ := (hasTys_sound hν hK ts s f).get n
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    refine ty_enum h fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.length_map] at hi hl
    have := hg i hi (by simp; omega)
    simpa using this
  | seq ts =>
    have n := Or.resolve_left (show _ ∨ _ from n) (by decide)
    obtain ⟨hl, hg⟩ := (hasTys_sound hν hK ts s f).get n
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    refine ty_tuple_seq h fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.length_map] at hi hl
    have := hg i hi (by simp; omega)
    simpa using this
  | tuple ts =>
    have n := Or.resolve_left (show _ ∨ _ from n) (by decide)
    obtain ⟨hl, hg⟩ := (hasTys_sound hν hK ts s f).get n
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    show M.In (M.tuple _) (M.Product (M.tuple (Ty.dens M ν _)))
    rw [Ty.dens_eq]
    refine ty_tuple h (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    simpa using hg i h1 h2
  | times ts =>
    have n := Or.resolve_left (show _ ∨ _ from n) (by decide)
    obtain ⟨hl, hg⟩ := (hasTys_sound hν hK ts s f).get n
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    simp only [List.length_map] at hl
    refine (in_set h).2 fun x hx => ?_
    show M.In x (M.Product (M.tuple (Ty.dens M ν _)))
    rw [Ty.dens_eq]
    obtain ⟨h1, h2, h3⟩ := (holds_mem_Product h).1 (show M.In x (M.Product (M.tuple _)) from hx)
    refine (holds_mem_Product h).2 ⟨h1, by rw [h2]; simp [hl], fun i hi => ?_⟩
    simp only [List.length_map] at hi
    have hS := hg i (by omega) (by simpa using hi)
    simp only [List.getElem_map] at hS ⊢
    have hx := h3 i (by simp; omega)
    simp only [List.getElem_map] at hx
    exact (in_set h).1 hS _ hx
  | proj hi t =>
    have ht := hasTy_sound hν hK t s f n.1
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    replace ht : M.In _ (M.Product (M.tuple (Ty.dens M ν _))) := ht
    rw [Ty.dens_eq] at ht
    have := ty_proj h ht (by simpa using hi)
    simp only [List.getElem_map] at this
    exact this
  | field hk t =>
    have ht := hasTy_sound hν hK t s f n.1
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    refine ty_get h (mem_withRow ?_) ht
    rw [Ty.denFields_eq]; exact List.mem_map.2 ⟨_, hk, rfl⟩
  | all hx t tb =>
    simp only [den]; split <;> (try split) <;> exact ty_All h _
  | ex hx t tb =>
    simp only [den]; split <;> (try split) <;> exact ty_Ex h _
  | allAny hx tb =>
    simp only [den]; split <;> (try split) <;> exact ty_All h _
  | exAny hx tb =>
    simp only [den]; split <;> (try split) <;> exact ty_Ex h _
  | choose hx ha t tb =>
    have hc := ty_bChoose h (hasTy_sound hν hK t s f n.1) n.2
    simp only [den]; split
    · contradiction
    · simpa using hc
  | filter hx t tb => exact ty_subsetOf h _ (hasTy_sound hν hK t s f n)
  | map hx t tb =>
    exact ty_setOfAll h fun u hu => hasTy_sound hν hK tb (std_cons hx s)
      (inTys_bind ((in_set h).1 (hasTy_sound hν hK t s f n.1) u hu) f) (n.2 u hu)
  | fcn hx t tb =>
    have hs := hasTy_sound hν hK t s f n.1
    exact ty_Fcn h hs fun u hu => hasTy_sound hν hK tb (std_cons hx s)
      (inTys_bind ((in_set h).1 hs u hu) f) (n.2 u hu)
  | select hx t tb =>
    obtain ⟨F, hF, hFs⟩ := preludeScope_select (M := M)
    have l : ρ.lookup "SelectSeq" = some (.op F) := (s.1 _ (by decide)).trans hF
    simp only [den, l]
    rw [hFs (M.den ρ _) (fun m u => M.den ((_, .exp fun _ => u) :: ρ) _ m) m]
    exact ty_selectOf h _ (hasTy_sound hν hK t s f n)
  | except tf tu => exact hasUpdates_sound hν hK tu s f (hasTy_sound hν hK tf s f n.1) n.2
  | domTuple t =>
    have n := Or.resolve_left (show _ ∨ _ from n) (by decide)
    have ht : M.In _ (M.Product (M.tuple (Ty.dens M ν _))) := hasTy_sound hν hK t s f (n _ (.head _))
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    show M.In (M.DOMAIN _) (M.SUBSET M.Int)
    rw [((holds_mem_Product h).1 ht).2.1]; exact ty_intvl h _ _
  | @domRec _ r fs w ha t =>
    have n := Or.resolve_left (show _ ∨ _ from n) (by decide)
    have ht : M.In _ (M.recs (withRow ν (Ty.denFields M ν fs) w)) := hasTy_sound hν hK t s f (n _ (.head _))
    rw [den_prim (σ := σ) s (by decide) (by decide)]
    show M.In (M.DOMAIN _) (M.SUBSET M.String)
    rw [((holds_mem_EnumFuncSet h (by simp)).1 ht).2.1]
    refine ty_enum h fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    refine ty_str h (withRow_ascii hν (fun g hg => ?_) w g hg)
    rw [Ty.denFields_eq] at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ha g' hg'
  | @record _ fs Fs hd ts =>
    have n : ∀ c ∈ M.NeedFields ρ σ fs, c m := n
    rw [NeedFields_eq] at n
    obtain ⟨hn, hg⟩ := hasFields_sound hν hK ts s f
    have hl : fs.length = Fs.length := by simpa using congrArg List.length hn
    have e1 : fs.map (fun f => M.str f.1) = (fs.map (·.1)).map M.str := by rw [List.map_map]; rfl
    have e2 : ((Ty.denFields M ν Fs).map fun f => M.str f.1) = (fs.map (·.1)).map M.str := by
      rw [Ty.denFields_eq, hn, List.map_map, List.map_map]; rfl
    have e3 : (M.denFields ρ fs).map (· m) = fs.map fun f => M.den ρ f.2 m := by rw [denFields_eq, List.map_map]; rfl
    have e4 : (Ty.denFields M ν Fs).map (·.2) = Fs.map fun f => f.2.den M ν := by rw [Ty.denFields_eq, List.map_map]; rfl
    show M.In (M.Fcn (M.enum (fs.map fun f => M.str f.1)) fun y =>
      M.Case (M.tuple ((fs.map fun f => M.str f.1).map (M.eq y))) (M.tuple ((M.denFields ρ fs).map (· m))))
      (M.recs (Ty.denFields M ν Fs))
    rw [recs, e2, e4, e1, e3]
    refine ty_recordOf h (hn ▸ hd) (by simp) (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    simp only [List.getElem_map]
    exact hg i h1 h2 (n _ (List.mem_map.2 ⟨fs[i], List.getElem_mem h1, rfl⟩))
  | @recordSet _ fs Fs ts =>
    have n : ∀ c ∈ M.NeedFields ρ σ fs, c m := n
    rw [NeedFields_eq] at n
    obtain ⟨hn, hg⟩ := hasFields_sound hν hK ts s f
    have hl : fs.length = Fs.length := by simpa using congrArg List.length hn
    have e2 : ((Ty.denFields M ν Fs).map fun f => M.str f.1) = fs.map fun f => M.str f.1 := by
      have := congrArg (List.map M.str) hn
      rw [List.map_map, List.map_map, List.map_map] at this
      rw [Ty.denFields_eq, List.map_map]; exact this.symm
    have e3 : (M.denFields ρ fs).map (· m) = fs.map fun f => M.den ρ f.2 m := by rw [denFields_eq, List.map_map]; rfl
    have e4 : (Ty.denFields M ν Fs).map (·.2) = Fs.map fun f => f.2.den M ν := by rw [Ty.denFields_eq, List.map_map]; rfl
    have e5 : M.den ρ (.recordSet fs) m =
        M.EnumFuncSet (M.tuple (fs.map fun f => M.str f.1)) (M.tuple ((M.denFields ρ fs).map (· m))) := by rw [den]
    have e6 : (Ty.set (.record Fs none)).den M ν = M.SUBSET (M.recs (Ty.denFields M ν Fs)) := rfl
    rw [e5, e6, recs, e2, e4, e3]
    refine ty_EnumFuncSet h (by simp) (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    have := hg i h1 (by simpa using h2)
    simp only [List.getElem_map] at this ⊢
    exact this (n _ (List.mem_map.2 ⟨fs[i], List.getElem_mem h1, rfl⟩))
  | @case _ arms _ ts =>
    have n : (∃ a ∈ M.NeedArms ρ σ arms, M.holds (a.1 m)) ∧ ∀ a ∈ M.NeedArms ρ σ arms, M.holds (a.1 m) → a.2 m := n
    rw [NeedArms_eq] at n
    have hg := hasArms_sound hν hK ts s f
    simp only [den, denArms_eq, List.map_map]
    refine ty_Case h (by simp) ?_ fun i hi hp => ?_
    · obtain ⟨⟨_, ha, hp⟩, -⟩ := n
      obtain ⟨a, hm, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      exact ⟨i, by simpa using hi, by simpa using hp⟩
    · simp only [List.length_map] at hi
      simp only [List.getElem_map] at hp ⊢
      exact hg _ (List.getElem_mem hi) (n.2 _ (List.mem_map.2 ⟨arms[i], List.getElem_mem hi, rfl⟩) hp)
  | @caseOther _ arms o _ ts to =>
    have n : (∀ a ∈ M.NeedArms ρ σ arms, M.holds (a.1 m) → a.2 m) ∧
      ((∀ a ∈ M.NeedArms ρ σ arms, ¬ M.holds (a.1 m)) → M.Need ρ σ o m) := n
    rw [NeedArms_eq] at n
    have hg := hasArms_sound hν hK ts s f
    simp only [den, denArms_eq, List.map_map]
    refine ty_CaseOther h (by simp) (fun i hi hp => ?_) fun hn => hasTy_sound hν hK to s f (n.2 fun _ ha => ?_)
    · simp only [List.length_map] at hi
      simp only [List.getElem_map] at hp ⊢
      exact hg _ (List.getElem_mem hi) (n.1 _ (List.mem_map.2 ⟨arms[i], List.getElem_mem hi, rfl⟩) hp)
    · obtain ⟨a, hm, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      have := hn i (by simpa using hi)
      simp only [List.getElem_map] at this; exact this
  | letIn hx td tb =>
    exact hasTy_sound hν hK tb (std_cons hx s) ⟨inTys_cons_at (fun c => hasTy_sound hν hK td s f c) f.1,
      fun hp => inTys_cons_at (fun c => hasTy_sound hν hK td s (f.next hp) c) (f.2 hp)⟩ n

theorem hasTys_sound {K : _root_.String → _root_.String → Prop} {ν : Assign U}
    (hν : ν.Ok) (hK : ∀ s C, K s C → M.In (M.str s) (ν.ty C)) {Γ : Tys} {es : List Expr} {Ts : List Ty} (t : HasTys K Γ es Ts)
    {ρ : Scope U} {σ} (s : M.Std ρ) {m : Moment U} (f : M.InTys ν Γ ρ σ m) : M.ArgsOk ν m (M.Needs ρ σ es) Ts := by
  cases t with
  | nil => trivial
  | cons t ts => exact ⟨fun n => hasTy_sound hν hK t s f n, hasTys_sound hν hK ts s f⟩

theorem hasFields_sound {K : _root_.String → _root_.String → Prop} {ν : Assign U}
    (hν : ν.Ok) (hK : ∀ s C, K s C → M.In (M.str s) (ν.ty C)) {Γ : Tys} {fs : List (_root_.String × Expr)}
    {Fs : List (_root_.String × Ty)} (t : HasFields K Γ fs Fs) {ρ : Scope U} {σ} (s : M.Std ρ) {m : Moment U}
    (f : M.InTys ν Γ ρ σ m) : M.FieldsOk ν ρ σ m fs Fs := by
  cases t with
  | nil => exact ⟨rfl, fun i h1 => absurd h1 (by simp)⟩
  | cons t ts =>
    have h0 := hasTy_sound hν hK t s f
    obtain ⟨hn, hg⟩ := hasFields_sound hν hK ts s f
    refine ⟨by simp [hn], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact h0
    | succ i => exact hg i (by simpa using h1) (by simpa using h2)

theorem hasArms_sound {K : _root_.String → _root_.String → Prop} {ν : Assign U}
    (hν : ν.Ok) (hK : ∀ s C, K s C → M.In (M.str s) (ν.ty C)) {Γ : Tys} {as : List (Expr × Expr)} {T : Ty}
    (t : HasArms K Γ as T) {ρ : Scope U} {σ} (s : M.Std ρ) {m : Moment U} (f : M.InTys ν Γ ρ σ m) :
    ∀ a ∈ as, M.Need ρ σ a.2 m → M.In (M.den ρ a.2 m) (T.den M ν) := by
  cases t with
  | nil => exact fun a ha => absurd ha (by simp)
  | cons tp t ts =>
    have h0 := hasTy_sound hν hK t s f
    have hg := hasArms_sound hν hK ts s f
    exact fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ h0) (hg a)

theorem hasUpdates_sound {K : _root_.String → _root_.String → Prop} {ν : Assign U}
    (hν : ν.Ok) (hK : ∀ s C, K s C → M.In (M.str s) (ν.ty C)) {Γ : Tys} {us : List (List Expr × Expr)} {T : Ty}
    (t : HasUpdates K Γ T us) {ρ : Scope U} {σ} (s : M.Std ρ) {m : Moment U} (f : M.InTys ν Γ ρ σ m) {v : U}
    (hv : M.In v (T.den M ν)) (n : M.needUpdates m v (M.NeedUpdates ρ σ us)) :
    M.In ((M.denUpdates ρ us).foldl (fun v (p, e) => M.update v (p.map (· m)) (e · m)) v) (T.den M ν) := by
  cases t with
  | nil => exact hv
  | cons tp te ts =>
    exact hasUpdates_sound hν hK ts s f (hasPath_sound h hν tp hv n.1 fun w hw c =>
      hasTy_sound hν hK te (std_cons (by decide) s) (inTys_bind hw f) c) n.2
end

end
end Model
end Manyanlib.Ref.Spec
