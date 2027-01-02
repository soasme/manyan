import Manyanlib.Ref.Spec.Written
import Manyanlib.Ref.Spec.TemporalRun
import Manyanlib.Ref.Spec.Bridge
import Manyanlib.Ref.Spec.OpenRun
import Manyanlib.Ref.Spec.LazyWalk
import Manyanlib.Ref.Spec.LazyFcn
import Manyanlib.Ref.Spec.FcnDepth
import Manyanlib.Ref.Spec.Unread
import Manyanlib.Ref.Spec.MonoNeg
import Manyanlib.Ref.Spec.UniqModule

/-!
# What `manyan-sem proof` prints, each line by its theorem

Each line that says a verdict of `ref model` is proved is made by
`claim` of the theorem that proves it, applied to the premises the
report has checked: a line no theorem backs does not compile. A line
says "as written" where the premises of the theorem of
`Manyanlib/Ref/Spec/Written.lean` hold too, of the module as written. A
property's line ends "(tsem)" where `tsemOk?` covers it too, and the
theorems of `Manyanlib/Ref/Spec/TemporalRun.lean` say it of `tsem`, the
fairness read as the model's formulas (`model_property_holds_tsem`,
`model_property_violated_tsem`); "(tsem, spec)" where they say it of the
specification as `tsem` reads it too (`model_property_holds_spec`, and
`model_property_violated_spec` where `initPlain?` holds). A property `F -+-> G`, which the tableau
cannot say, is proved where `whileOk?` covers it, as `While.check`
answers it: of `Spec.Model.WhilePlus`, `F` and `G` read as `tsem` reads
them (`model_whilePlus_holds`, `model_whilePlus_violated`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

/-- The line `s`, which `_ : P` proves (of the theorems, their models
taken in `Type`). -/
def claim {P : Prop} (_ : P) (s : _root_.String) : _root_.String := s

/-- `ref model` checks each invariant and property by its name. -/
theorem mkModel_names {m : Module} {cfg : Config} {md : Ref.Model} (h : mkModel m cfg none = .ok md) :
    (∀ x e, (x, e) ∈ md.invariants → e = .name x) ∧ (∀ x e, (x, e) ∈ md.properties → e = .name x) := by
  unfold mkModel at h
  obtain ⟨w, -, h⟩ := bind_ok h
  obtain ⟨states, -, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h
    exact ⟨fun x e he => by simp at he; obtain ⟨_, _, rfl, rfl⟩ := he; rfl,
      fun x e he => by simp at he; obtain ⟨_, _, rfl, rfl⟩ := he; rfl⟩
  · cases h
    exact ⟨fun x e he => by simp at he; obtain ⟨_, _, rfl, rfl⟩ := he; rfl,
      fun x e he => by simp at he; obtain ⟨_, _, rfl, rfl⟩ := he; rfl⟩
  · exfalso; revert h; simp [undef, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Of the substituted names `Ns`, those `D` defines without parameters
whose value `val` finds. -/
def valued (val : Expr → Option Val) (D : List (_root_.String × List _root_.String × Expr)) (Ns : List _root_.String) :
    List _root_.String :=
  Ns.filter fun N => match D.find? (·.1 == N) with
    | some (_, [], d) => (val d).isSome
    | _ => false

/-- What the theorems of the module as written take of it: its
flattening `fm`, the configuration's constants `vs` and the definitions
`D'` without them (`writtenConsts?`), and its operator constants `ops`
and the definitions `D''` without them too (`opSubsts?`). -/
structure Written (mods : List Module) (m : Module) (Ns : List _root_.String) (O S : List (_root_.String × _root_.String))
    (val : Expr → Option Val) (D : List (_root_.String × List _root_.String × Expr)) (Γ : List (_root_.String × Val)) where
  fm : Module
  vs : List (_root_.String × Val)
  D' : List (_root_.String × List _root_.String × Expr)
  ops : List (_root_.String × List _root_.String × Expr)
  D'' : List (_root_.String × List _root_.String × Expr)
  hfl : flattenParts mods m [] (mods.length + 1) = .ok fm
  hcs : writtenConsts? val (Γ.map (·.1)) (valued val D Ns) O D = some (vs, D')
  hops : opSubsts? ((Γ ++ vs).map (·.1)) S D' = some (ops, D'')
  hob : ops.all (fun q => writtenOk? mods m fm D'' ((Γ ++ vs).map (·.1)) [] O q.2.2) = true
  hlb : letsOk? (O.map (·.1)) (substLets mods m fm) = true

/-- `Written`, where `m` flattens, `writtenConsts?` finds the constants and
`opSubsts?` the operator constants, and `writtenOk?` holds of each's definition, and the
`LET`s of the instances' substitutions are `letsOk?`. -/
def written? (mods : List Module) (m : Module) (Ns : List _root_.String) (O S : List (_root_.String × _root_.String))
    (val : Expr → Option Val) (D : List (_root_.String × List _root_.String × Expr)) (Γ : List (_root_.String × Val)) :
    Option (Written mods m Ns O S val D Γ) :=
  match hfl : flattenParts mods m [] (mods.length + 1), hcs : writtenConsts? val (Γ.map (·.1)) (valued val D Ns) O D with
  | .ok fm, some (vs, D') => match hops : opSubsts? ((Γ ++ vs).map (·.1)) S D' with
    | some (ops, D'') =>
      if hob : ops.all (fun q => writtenOk? mods m fm D'' ((Γ ++ vs).map (·.1)) [] O q.2.2) = true then
        if hlb : letsOk? (O.map (·.1)) (substLets mods m fm) = true then
          some ⟨fm, vs, D', ops, D'', hfl, hcs, hops, hob, hlb⟩
        else none
      else none
    | none => none
  | _, _ => none

/-- Each atom passes `p`, where `find?` finds none that fails it. -/
theorem Ltl.All_of_find {α} {p : α → Bool} {f : Ltl α} (h : f.atoms.find? (fun a => !p a) = none) :
    f.All fun a => p a = true :=
  Ltl.All_of_atoms fun a ha => by simpa using List.find?_eq_none.1 h a ha

theorem all_right {l rest : List Expr} {p : Expr → Bool} (h : (l ++ rest).all p = true) : rest.all p = true :=
  List.all_eq_true.2 fun e he => List.all_eq_true.1 h e (List.mem_append_right _ he)

theorem all_flatMap {α} {g : α → List Expr} {p : Expr → Bool} {l : List α} {rest : List Expr}
    (h : (l.flatMap g ++ rest).all p = true) : ∀ a ∈ l, (g a).all p = true := fun a ha =>
  List.all_eq_true.2 fun e he => List.all_eq_true.1 h e (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, he⟩))

/-- Of a property `x`, what a theorem says of the formula of each
expression of `x`, said of `e`'s, `f`: where `x` is of `e` alone. The formula is
the one `toLtl` writes with each `CASE` taken to leave no value open, which it is
where `toLtl` writes one with fewer (`toLtl_mono`). -/
theorem pick_holds {x : _root_.String} {e : Expr} {f : Formula} {props : List (_root_.String × Expr)} {c : Ctx}
    {A : Formula → Prop} {C : Expr → Formula → Prop}
    (h : ∃ e' f' Z, (x, e') ∈ props ∧ toLtl c [] false e' 0 Z = .ok f' ∧ (A f' → C e' f'))
    (hu : ∀ e', (x, e') ∈ props → e' = e) (hf : toLtl c [] false e 0 Calm.assumed = .ok f) (ha : A f) : C e f := by
  obtain ⟨e', f', Z, he', hf', k⟩ := h
  obtain rfl := hu e' he'
  have := toLtl_mono (c := c) (Z₁ := Z) (Z₂ := Calm.assumed) (fun _ _ _ _ => rfl) [] false e' 0 f' hf'
  rw [hf] at this; cases this; exact k ha

/-- `pick_holds` of a theorem that says something of the `CASE`s the formula was written
with too (`CalmIn`): said of those, not of all taken to leave no value open. -/
theorem pick_calm {x : _root_.String} {e : Expr} {f : Formula} {props : List (_root_.String × Expr)} {c : Ctx}
    {A : Formula → Prop} {C : Expr → Calm → Formula → Prop}
    (h : ∃ e' f' Z, (x, e') ∈ props ∧ toLtl c [] false e' 0 Z = .ok f' ∧ (A f' → C e' Z f'))
    (hu : ∀ e', (x, e') ∈ props → e' = e) (hf : toLtl c [] false e 0 Calm.assumed = .ok f) (ha : A f) :
    ∃ Z, toLtl c [] false e 0 Z = .ok f ∧ C e Z f := by
  obtain ⟨e', f', Z, he', hf', k⟩ := h
  obtain rfl := hu e' he'
  have := toLtl_mono (c := c) (Z₁ := Z) (Z₂ := Calm.assumed) (fun _ _ _ _ => rfl) [] false e' 0 f' hf'
  rw [hf] at this; cases this; exact ⟨Z, hf', k ha⟩

/-- `pick_holds` of a theorem that gives a lasso too, whose formula was written with the
`CASE`s it left no value open at. -/
theorem pick_violated {x : _root_.String} {e : Expr} {f : Formula} {props : List (_root_.String × Expr)} {md : Ref.Model}
    {A : Formula → Prop}
    {C : Expr → Formula → (trace : List State) → (j : _root_.Nat) → j < trace.length → Prop}
    (h : ∃ e' f', (x, e') ∈ props ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length),
        toLtl md.c [] false e' 0 (md.settledOn trace j hj) = .ok f' ∧ (A f' → C e' f' trace j hj))
    (hu : ∀ e', (x, e') ∈ props → e' = e) (hf : toLtl md.c [] false e 0 Calm.assumed = .ok f) (ha : A f) :
    ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), C e f trace j hj := by
  obtain ⟨e', f', he', trace, j, hj, hf', k⟩ := h
  obtain rfl := hu e' he'
  have := toLtl_mono (c := md.c) (Z₁ := md.settledOn trace j hj) (Z₂ := Calm.assumed) (fun _ _ _ _ => rfl) [] false e' 0 f' hf'
  rw [hf] at this; cases this; exact ⟨trace, j, hj, k ha⟩

/-- A lasso's claim, of a premise the report has checked. -/
theorem lasso_of {T : Prop} {C : (trace : List State) → (j : _root_.Nat) → j < trace.length → Prop}
    (h : ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), T → C trace j hj) (ht : T) :
    ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), C trace j hj :=
  let ⟨trace, j, hj, k⟩ := h; ⟨trace, j, hj, k ht⟩

/-- Of the invariant `x` that `ref model` checks of `m` by its name, its line where the module with each
`LET` its own name (`Module.uniq`) is of the fragment, `ref` is run on it, and the theorems of
`UniqModule.lean` say of `m` what theirs say of it: `none` where it is not, or `m` is not
configured by `INIT` and `NEXT`. -/
def uniqInvariant (m : Module) (cfg : Config) (md : Ref.Model) (hmd : mkModel m cfg none = .ok md)
    {x e} (hxe : (x, e) ∈ md.invariants) : Option _root_.String :=
  if hs : cfg.spec = none then
    match hw' : mkWorld m.uniq cfg with
    | .error _ => none
    | .ok w' =>
      match hmd' : mkModel m.uniq cfg none with
      | .error _ => none
      | .ok md' =>
        match hf : fragmentOf? m.uniq cfg w' md' with
        | none => none
        | some (order, S, Rs) =>
          let ⟨hsub, hord, hok, hspec⟩ := fragmentOf?_sound hf
          let defs' := readDefs m.uniq cfg order
          let O' := opsOf defs' S
          if hinv : invOk? (kindsAt m.uniq cfg defs') O' Rs defs' e then
            if hl : laterOk? (readDefs m cfg order) = true ∧ laterOk? defs' = true then
              let hinv' : ∀ e', (x, e') ∈ md'.invariants → invOk? (kindsAt m.uniq cfg defs') O' Rs defs' e' = true :=
                fun e' he' => by
                  rw [(mkModel_names hmd').1 x e' he', ← (mkModel_names hmd).1 x e hxe]; exact hinv
              some (claim (P := _ ∧ _)
                ⟨fun r h hx => model_invariant_holds_uniq.{0} hs hsub hw' hmd' hmd hord hok hspec hl.1 hl.2
                    (r := r) h hxe hinv hx,
                 fun d h => model_invariant_violated_uniq.{0} hs hsub hw' hmd' hmd hord hok hspec hl.1 hl.2
                    (d := d) h hinv'⟩
                s!"invariant {x} proved")
            else none
          else none
  else none

/-- Why `ref model` answers nothing, where it gives `e`. -/
def says : Err → _root_.String
  | .unknown why => s!"manyan-sem model says unknown: {why}"
  | .undef why | .undefBool why => s!"manyan-sem model says undefined: {why}"

/-- `line`, unless it claims a verdict of `subject` proved that `ref model` does not give, for `why`: a
theorem says that what `ref` answers is right, and nothing where it answers nothing; or says `subject` is not of
the fragment, where `ref` answers nothing of it: that answer is the reason. -/
def answeredOnly (why : Option _root_.String) (subject line : _root_.String) : _root_.String :=
  match why with
  | some why => if line.startsWith (subject ++ " proved") || line.endsWith " is not of the fragment" then s!"{subject} not proved: {why}" else line
  | none => line

/-- The `SPECIFICATION` of a configuration whose verdicts are also of its behaviors as `tsem` reads it
(`Bridge.lean`): `tsemOk?` covers it, and `initPlain?` and `initStateOk?` hold of the model. -/
def behaviorsOf (θ : Kinds) (O Rs : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (cfg : Config) (md : Ref.Model) :
    Option {s : _root_.String // cfg.spec = some s ∧ tsemOk? md.c θ O Rs defs true (.name s) = true ∧
      initPlain? md = true ∧ initStateOk? defs md = true} :=
  match cfg.spec with
  | some s =>
    if h : tsemOk? md.c θ O Rs defs true (.name s) = true ∧ initPlain? md = true ∧ initStateOk? defs md = true
    then some ⟨s, rfl, h⟩ else none
  | none => none

/-- Of each assumption of `m`, whether a theorem says `ref model` is
right of it, TRUE or FALSE (`model_assume_holds`, as written
`written_assume_holds`; or, of functions kept unevaluated, `model_assume_lazy`), one line each. -/
def assumeReport (mods₀ : List Module) (m₀ : Module) (Ns : List _root_.String) (O : List (_root_.String × _root_.String))
    (m : Module) (cfg : Config) (w : World) (hw : mkWorld m cfg = .ok w) : List _root_.String :=
  match hm : moduleOf? m cfg w with
  | none => [s!"not proved: {fragmentWhy m cfg w none} is not of the fragment"]
  | some (order, S, Rs) =>
    let ⟨hsub, hord, hok⟩ := moduleOf?_sound hm
    let defs := reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order
    let θ := kindsAt m cfg defs
    let O' := opsOf defs S
    let Γ := constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length
    let val := worldVal? θ O' Rs w fuel
    m.assumes.zipIdx.map fun (a, i) =>
      answeredOnly (match (world .exec w).ev .empty [] a >>= asBool with
        | .error e => some (says e)
        | .ok _ => none) s!"assumption {i + 1}" <|
      if ha : core? θ O' Rs a then
        let line := claim (fun n b ev => model_assume_holds.{0} hsub hw hord hok ha (n := n) (b := b) ev)
          s!"assumption {i + 1} proved"
        match written? mods₀ m₀ Ns O cfg.allSubsts val defs Γ with
        | some W =>
          -- an assumption `ref` wrote another way (`Module.rewriteForms`) is not one of the module as written
          if (m₀.assumes ++ mods₀.flatMap (·.assumes)).any (·.same a) then
            if hwr : writtenOkL? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O a then
              claim (fun n b ev => written_assume_holds.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hord W.hcs W.hops W.hob W.hlb hok ha (n := n) (b := b) ev (by exact hwr))
                s!"{line} as written"
            else line
          else line
        | none => line
      else
        let notProved0 := s!"assumption {i + 1} not proved: {shortly (coreWhy θ defs O' Rs a)} is not of the fragment"
        -- functions kept unevaluated, applied, `EXCEPT`ed and compared (`LazyRep.lean`), functions of sets and
        -- `\in DOMAIN` (`LazyFcn.lean`): not written out, so not "as written"; tried where nothing above proves it
        let notProved :=
          if hl : lazyE? θ O' Rs (lazyDefs θ O' Rs defs) (lazyOps θ O' Rs defs (lazyDefs θ O' Rs defs) a) 0 a then
            claim (fun n b ev => model_assume_lazy.{0} hsub hw hord hok hl (n := n) (b := b) ev)
              s!"assumption {i + 1} proved"
          else if hl : topF? θ O' Rs (lazyDefsAll θ O' Rs defs) a then
            claim (fun n b ev => model_assume_lazyF.{0} hsub hw hord hok hl (n := n) (b := b) ev)
              s!"assumption {i + 1} proved"
          else notProved0
        if hlat : laterOk? defs = true then
          -- a recursive set that only grows, the assumption leaving elements out of it: `ref` finds the
          -- expansion of its upper bound TRUE (`model_assume_holds_unfoldN`)
          let leftOut :=
            match hq : defs.find? (unfCandN? a) with
            | some (x, ps, .bind .filter y S' p) =>
              match hk : (List.range 13).find? (fun k => core? θ O' Rs (unfoldN x (x ++ "!1") (x ++ "!2") y ps S' p a k) &&
                  okTrue? ((tie Oracle.exec w fuel).ev .empty [] (unfoldN x (x ++ "!1") (x ++ "!2") y ps S' p a k) >>= asBool)) with
              | some k =>
                claim (have hk' := List.find?_some hk
                  model_assume_holds_unfoldN.{0} hsub hw hord hok hlat (List.mem_of_find?_eq_some hq)
                    (List.find?_some hq) (Bool.and_eq_true_iff.1 hk').1 (okTrue?_eq (Bool.and_eq_true_iff.1 hk').2))
                  s!"assumption {i + 1} proved"
              | none => notProved
            | _ => notProved
          -- a recursive set that only grows, the assumption denying a claim of it that `ref` finds FALSE: the claim's
          -- expansion is TRUE, so the claim holds in every fixed point and the assumption fails (`model_assume_fails_unfold`)
          let failing :=
            match hd : dual? a with
            | some a' =>
              match hq : defs.find? (unfCand? a') with
              | some (x, ps, .bind .filter y S' p) =>
                match hk : (List.range 13).find? (fun k => core? θ O' Rs (unfoldA x (x ++ "!1") (x ++ "!2") y ps S' p a' k) &&
                    okTrue? ((tie Oracle.exec w fuel).ev .empty [] (unfoldA x (x ++ "!1") (x ++ "!2") y ps S' p a' k) >>= asBool)) with
                | some k =>
                  if (world .exec w).ev .empty [] a >>= asBool matches .ok false then
                    claim (have hk' := List.find?_some hk
                      model_assume_fails_unfold.{0} hsub hw hord hok hlat hd (List.mem_of_find?_eq_some hq)
                        (List.find?_some hq) (Bool.and_eq_true_iff.1 hk').1 (okTrue?_eq (Bool.and_eq_true_iff.1 hk').2))
                      s!"assumption {i + 1} proved"
                  else leftOut
                | none => leftOut
              | _ => leftOut
            | none => leftOut
          -- a recursive set that only grows, expanded: `ref` finds the expansion TRUE (`model_assume_holds_unfold`)
          match hq : defs.find? (unfCand? a) with
          | some (x, ps, .bind .filter y S' p) =>
            match hk : (List.range 13).find? (fun k => core? θ O' Rs (unfoldA x (x ++ "!1") (x ++ "!2") y ps S' p a k) &&
                okTrue? ((tie Oracle.exec w fuel).ev .empty [] (unfoldA x (x ++ "!1") (x ++ "!2") y ps S' p a k) >>= asBool)) with
            | some k =>
              claim (have hk' := List.find?_some hk
                model_assume_holds_unfold.{0} hsub hw hord hok hlat (List.mem_of_find?_eq_some hq)
                  (List.find?_some hq) (Bool.and_eq_true_iff.1 hk').1 (okTrue?_eq (Bool.and_eq_true_iff.1 hk').2))
                s!"assumption {i + 1} proved"
            | none => failing
          | _ => failing
        else notProved

/-- What `ref model` answers of `md`, as `Manyanlib.check` asks it: the assumptions first, and `none` where one is FALSE. -/
def modelAnswer (w : World) (m : Module) (md : Ref.Model) : Except Err (Option Manyanlib.Ref.Answer) :=
  match m.assumes.foldlM (fun ok a => if ok then (world .exec w).ev .empty [] a >>= asBool else pure false) true with
  | .error e => .error e
  | .ok false => .ok none
  | .ok true => some <$> md.answer [16, 256, 4096, 65536]

/-- Of each verdict `ref model` gives of `m` and `cfg`, whether a theorem
says it is right in every model of TLAPS's axioms: the assumptions,
which it checks first, the invariants, deadlock and each property, one
line each, and of the module as written where its theorem's premises
hold of `m₀`, as `Written` and `writtenOk?` find them. -/
def proofReport (mods₀ : List Module) (m₀ : Module) (Ns : List _root_.String) (O : List (_root_.String × _root_.String))
    (m : Module) (cfg : Config) (w : World) (hw : mkWorld m cfg = .ok w) (md : Ref.Model)
    (hmd : mkModel m cfg none = .ok md) : List _root_.String :=
  (if (moduleOf? m cfg w).isSome then assumeReport mods₀ m₀ Ns O m cfg w hw else []) ++
  match hf : fragmentOf? m cfg w md with
  -- a theorem says that what `ref model` answers is right: where it answers nothing, so does the proof
  | none => match modelAnswer w m md with
    | .error (.unknown why) => [s!"unknown: {why}"]
    -- undefined is a definite answer, and no theorem here says it is right
    | .error (.undef why) | .error (.undefBool why) => [s!"not proved: manyan-sem model says undefined: {why}"]
    | _ => [s!"not proved: {fragmentWhy m cfg w (some md)} is not of the fragment"]
  | some (order, S, Rs) =>
    let ⟨hsub, hord, hok, hspec⟩ := fragmentOf?_sound hf
    let ⟨hinvs, hprops⟩ := mkModel_names hmd
    let defs := reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order
    let θ := kindsAt m cfg defs
    let O' := opsOf defs S
    let Γ := constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length
    let W? := written? mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ
    -- whether `writtenOk?` holds of `es` and the model's expressions
    let wok (W : Written mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ) (es : List Expr) :=
      (es ++ modelExprs md).all (writtenOkL? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O)
    -- what `ref model` answers, as `Manyanlib.check` asks it: the assumptions first
    let answer : Except _root_.String Manyanlib.Ref.Answer :=
      match modelAnswer w m md with
      | .error e => .error (says e)
      | .ok none => .error "an assumption is FALSE, so manyan-sem model answers no more"
      | .ok (some a) => .ok a
    -- why it answers nothing of an invariant `x`, of deadlock (`none`), or of a property `x`
    let cut : _root_.String := "manyan-sem model cuts its search short and does not answer it"
    let noInvariant (x : _root_.String) : Option _root_.String := match answer with
      | .error why => some why
      | .ok (.cut _ invs _) => if invs.any (·.1 == x) then none else some cut
      | .ok (.whole _) => none
    let noDeadlock : Option _root_.String := match answer with
      | .error why => some why
      | .ok (.cut _ _ d) => if d.isSome then none else some cut
      | .ok (.whole _) => none
    -- whether `ref model` reports the invariant `x` violated
    let violated (x : _root_.String) : Bool := match answer with
      | .ok (.whole v) => v.invariants.any (·.1 == x)
      | .ok (.cut _ invs _) => invs.any (·.1 == x)
      | .error _ => false
    let verdicts := match answer with
      | .ok (.whole v) => (While.verdict md v).properties
      | _ => []
    let noProperty (x : _root_.String) : Option _root_.String := match answer with
      | .error why => some why
      | .ok (.cut ..) => some cut
      | .ok (.whole _) => match verdicts.lookup x with
        | some (.error e) => some (says e)
        | _ => none
    (md.invariants.attach.map fun ⟨(x, e), hxe⟩ =>
      answeredOnly (noInvariant x) s!"invariant {x}" <|
      if hinv : invOk? θ O' Rs defs e then
        let hinv' : ∀ e', (x, e') ∈ md.invariants → invOk? θ O' Rs defs e' = true := fun e' he' => by
          rw [hinvs x e' he', ← hinvs x e hxe]; exact hinv
        let hold := fun r h hx => model_invariant_holds.{0} hsub hw hmd hord hok hspec (r := r) h hxe hinv hx
        let viol := fun d h => model_invariant_violated.{0} hsub hw hmd hord hok hspec (d := d) h hinv'
        -- of a `SPECIFICATION` `tsemOk?` covers, the verdicts are also of its behaviors as `tsem` reads it
        let line := match behaviorsOf θ O' Rs defs cfg md with
          | some ⟨sp, hs, hS, hp, hi⟩ =>
            claim (P := (_ ∧ _) ∧ (_ ∧ _))
              ⟨⟨hold, viol⟩,
               ⟨fun r h hx => model_invariant_holds_spec.{0} hsub hw hmd hord hok hspec (r := r) h hxe hinv hx hs hS hp hi,
                fun d h => model_invariant_violated_prefix.{0} hsub hw hmd hord hok hspec (d := d) h hinv' hs hp hi⟩⟩
              s!"invariant {x} proved"
          | none => claim (P := _ ∧ _) ⟨hold, viol⟩ s!"invariant {x} proved"
        match W? with
        | some W =>
          if hwr : wok W [e] then
            let hwr' : ∀ e', (x, e') ∈ md.invariants → (e' :: modelExprs md).all
                (writtenOkL? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O) = true := fun e' he' => by
              rw [hinvs x e' he', ← hinvs x e hxe]; exact hwr
            let whold := fun r h hx => written_invariant_holds.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
                W.hcs W.hops W.hob W.hlb hok hspec (r := r) h hxe hinv hx (by exact hwr)
            let wviol := fun d h => written_invariant_violated.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
                W.hcs W.hops W.hob W.hlb hok hspec (d := d) h hinv' (by exact hwr')
            match behaviorsOf θ O' Rs defs cfg md with
            | some ⟨sp, hs, hS, hp, hi⟩ =>
              claim (P := (_ ∧ _) ∧ _)
                ⟨⟨whold, wviol⟩,
                 fun r h hx => written_invariant_holds_spec.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
                   W.hcs W.hops W.hob W.hlb hok hspec (r := r) h hxe hinv hx (by exact hwr) hs hS hp hi⟩
                s!"{line} as written"
            | none => claim (P := _ ∧ _) ⟨whold, wviol⟩ s!"{line} as written"
          else line
        | none => line
      else if hl : invL? θ O' Rs (lazyDefs θ O' Rs defs) defs e then
        -- functions kept unevaluated (`LazyRep.lean`): the theorem says only that the invariant holds where
        -- `ref model` does not report it violated, so a violation is not claimed, nor "as written"
        if violated x then s!"invariant {x} not proved: its violation, of functions kept unevaluated, is not covered"
        else claim (fun r h hx => model_invariant_lazy.{0} hsub hw hmd hord hok hspec (r := r) h hxe hl hx)
          s!"invariant {x} proved"
      else if hl : invF? θ O' Rs defs e then
        -- functions of sets, `\in DOMAIN` (`LazyFcn.lean`): both halves
        let hinv' : ∀ e', (x, e') ∈ md.invariants → invF? θ O' Rs defs e' = true := fun e' he' => by
          rw [hinvs x e' he', ← hinvs x e hxe]; exact hl
        claim (P := _ ∧ _)
          ⟨fun r h hx => model_invariant_lazyF.{0} hsub hw hmd hord hok hspec (r := r) h hxe hl hx,
           fun d h => model_invariant_violated_lazyF.{0} hsub hw hmd hord hok hspec (d := d) h hinv'⟩
          s!"invariant {x} proved"
      else if hm : invMOk? θ O' Rs m.vars defs e then
        -- an instance's marked `ENABLED` named by the invariant's definition: `atomM` reads it (`invariantM_holds`)
        let hinv' : ∀ e', (x, e') ∈ md.invariants → invMOk? θ O' Rs m.vars defs e' = true := fun e' he' => by
          rw [hinvs x e' he', ← hinvs x e hxe]; exact hm
        claim (P := _ ∧ _)
          ⟨fun r h hx => model_invariant_holdsM.{0} hsub hw hmd hord hok hspec (r := r) h hxe hm hx,
           fun d h => model_invariant_violatedM.{0} hsub hw hmd hord hok hspec (d := d) h hinv'⟩
          s!"invariant {x} proved"
      else (uniqInvariant m cfg md hmd hxe).getD
        s!"invariant {x} not proved: {shortly (atomWhy θ defs O' Rs e)} is not of the fragment") ++
    (if hdl : md.deadlock then
      [answeredOnly noDeadlock "deadlock" <| match hna : md.next with
      | none => "deadlock not proved: there is no next-state action"
      | some a =>
        if hn : nextOk? θ O' Rs md then
          let reach := fun d h => model_deadlock_reached.{0} hsub hw hmd hord hok hspec hn (d := d) h
          let free := fun r h hd => model_deadlock_free.{0} hsub hw hmd hord hok hspec hn hdl (r := r) h hd hna
          let line := match behaviorsOf θ O' Rs defs cfg md with
            | some ⟨sp, hs, hS, hp, hi⟩ =>
              claim (P := (_ ∧ _) ∧ (_ ∧ _))
                ⟨⟨reach, free⟩,
                 ⟨fun d h => model_deadlock_reached_prefix.{0} hsub hw hmd hord hok hspec hn (d := d) h hs hp hi,
                  fun r h hd => model_deadlock_free_spec.{0} hsub hw hmd hord hok hspec hn hdl (r := r) h hd hna hs hS hp hi⟩⟩
                "deadlock proved"
            | none => claim (P := _ ∧ _) ⟨reach, free⟩ "deadlock proved"
          match W? with
          | some W =>
            if hwr : wok W [a.1] then
              let hwr' : ∀ a', md.next = some a' → (a'.1 :: modelExprs md).all
                  (writtenOkL? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O) = true := fun a' ha' => by
                rw [hna, Option.some.injEq] at ha'; subst ha'; exact hwr
              let wreach := fun d h => written_deadlock_reached.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
                  W.hcs W.hops W.hob W.hlb hok hspec hn (d := d) h (by exact hwr')
              let wfree := fun r h hd => written_deadlock_free.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
                  W.hcs W.hops W.hob W.hlb hok hspec hn hdl (r := r) h hd hna (by exact hwr')
              match behaviorsOf θ O' Rs defs cfg md with
              | some ⟨sp, hs, hS, hp, hi⟩ =>
                claim (P := (_ ∧ _) ∧ _)
                  ⟨⟨wreach, wfree⟩,
                   fun r h hd => written_deadlock_free_spec.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
                     W.hcs W.hops W.hob W.hlb hok hspec hn hdl (r := r) h hd hna (by exact hwr') hs hS hp hi⟩
                  s!"{line} as written"
              | none => claim (P := _ ∧ _) ⟨wreach, wfree⟩ s!"{line} as written"
            else line
          | none => line
        else if a.2.isEmpty then s!"deadlock not proved: {shortly (coreWhy θ defs O' Rs a.1)} is not of the fragment"
        else "deadlock not proved: the next-state action is evaluated with bindings"] else []) ++
    md.properties.attach.map fun ⟨(x, e), hxe⟩ =>
      answeredOnly (noProperty x) s!"property {x}" <|
      let old := match hf : toLtl md.c [] false e 0 Calm.assumed with
      | .ok f =>
        match hfa : (md.fairness.foldl .and f).atoms.find?
            (fun a => !(valsOk? Rs a.2 && propAtomOk? θ O' Rs m.vars defs a.2 a.1)) with
        | none =>
          let hu : ∀ e', (x, e') ∈ md.properties → e' = e := fun e' he' => (hprops x e' he').trans (hprops x e hxe).symm
          let ha := (Ltl.All_of_find hfa).imp fun a h => by simpa using h
          let A₀ : Formula → Prop := fun f' => (md.fairness.foldl .and f').All fun a => valsOk? Rs a.2 = true ∧
            propAtomOk? θ O' Rs m.vars defs a.2 a.1 = true
          let holds := fun r h hx => pick_calm (A := A₀)
            (model_property_holds_model.{0} hsub hw hmd hord hok hspec (r := r) (x := x) h hx) hu hf ha
          -- of the module as written, `writtenOkL?` of the model's expressions and `writtenAtomOk?` of each atom
          let aok (W : Written mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ) :=
            wok W [] && (md.fairness.foldl .and f).atoms.all (writtenAtomOk? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O)
          let haW (W : Written mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ) (hwr : aok W = true) :
              (md.fairness.foldl .and f).All fun a => valsOk? Rs a.2 = true ∧
                propAtomOk? θ O' Rs m.vars defs a.2 a.1 = true ∧
                writtenAtomOk? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O a = true :=
            Ltl.All_of_atoms fun a ha' => by
              have h1 := List.find?_eq_none.1 hfa a ha'
              simp at h1
              exact ⟨h1.1, h1.2, List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ hwr).2 a ha'⟩
          let wholds (W : Written mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ) (hwr : aok W = true) :=
            fun r h hx => pick_calm (A := fun f' => (md.fairness.foldl .and f').All fun a => valsOk? Rs a.2 = true ∧
                propAtomOk? θ O' Rs m.vars defs a.2 a.1 = true ∧
                writtenAtomOk? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O a = true) (written_property_holds_model.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub
              hw hmd hord W.hcs W.hops W.hob W.hlb hok hspec (r := r) (x := x) h hx
              (by exact all_right (Bool.and_eq_true _ _ ▸ hwr).1)) hu hf (by exact haW W hwr)
          -- of the behaviors of the specification as `tsem` reads it, where `behaviorsOf` finds it
          let wspec (W : Written mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ) (hwr : aok W = true)
              {sp : _root_.String} (hs : cfg.spec = some sp)
              (hS : tsemOk? md.c θ O' Rs defs true (.name sp) = true) (hp : initPlain? md = true)
              (hi : initStateOk? defs md = true) :=
            fun r h hx => pick_calm (A := fun f' => (md.fairness.foldl .and f').All fun a => valsOk? Rs a.2 = true ∧
                propAtomOk? θ O' Rs m.vars defs a.2 a.1 = true ∧
                writtenAtomOk? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O a = true)
              (written_property_holds_model_spec.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord W.hcs W.hops W.hob W.hlb
                hok hspec (r := r) (x := x) h hx hs hS hp hi) hu hf (by exact haW W hwr)
          let out := if hc : md.constraints.isEmpty ∧ md.actionConstraints.isEmpty then
            let viol := fun r h hx => pick_violated (A := A₀) (model_property_violated_model.{0}
              (hcon := List.isEmpty_iff.1 hc.1) (hacon := List.isEmpty_iff.1 hc.2) hsub hw hmd hord hok hspec
              (r := r) (x := x) h hx) hu hf ha
            let line := match behaviorsOf θ O' Rs defs cfg md with
              | some ⟨sp, hs, hS, hp, hi⟩ =>
                claim (P := (_ ∧ _) ∧ _) ⟨⟨holds, viol⟩, fun r h hx => pick_calm (A := A₀)
                  (model_property_holds_model_spec.{0} hsub hw hmd hord hok hspec (r := r) (x := x) h hx hs hS hp hi) hu hf ha⟩
                  s!"property {x} proved"
              | none => claim (P := _ ∧ _) ⟨holds, viol⟩ s!"property {x} proved"
            match W? with
            | some W =>
              if hwr : aok W = true then
                let wviol := fun r h hx => pick_violated (A := fun f' => (md.fairness.foldl .and f').All fun a => valsOk? Rs a.2 = true ∧
                propAtomOk? θ O' Rs m.vars defs a.2 a.1 = true ∧
                writtenAtomOk? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O a = true) (written_property_violated_model.{0}
                  (θ := θ) (vs := W.vs) (D' := W.D') (hcon := List.isEmpty_iff.1 hc.1)
                  (hacon := List.isEmpty_iff.1 hc.2) W.hfl hsub hw hmd hord W.hcs W.hops W.hob W.hlb hok hspec (r := r) (x := x) h hx
                  (by exact all_right (Bool.and_eq_true _ _ ▸ hwr).1)) hu hf (by exact haW W hwr)
                match behaviorsOf θ O' Rs defs cfg md with
                | some ⟨sp, hs, hS, hp, hi⟩ =>
                  claim (P := (_ ∧ _) ∧ _) ⟨⟨wholds W hwr, wviol⟩, wspec W hwr hs hS hp hi⟩ s!"{line} as written"
                | none => claim (P := _ ∧ _) ⟨wholds W hwr, wviol⟩ s!"{line} as written"
              else line
            | none => line
          else
            let line := match behaviorsOf θ O' Rs defs cfg md with
              | some ⟨sp, hs, hS, hp, hi⟩ =>
                claim (P := _ ∧ _) ⟨holds, fun r h hx => pick_calm (A := A₀)
                  (model_property_holds_model_spec.{0} hsub hw hmd hord hok hspec (r := r) (x := x) h hx hs hS hp hi) hu hf ha⟩
                  s!"property {x} proved"
              | none => claim holds s!"property {x} proved"
            let line := match W? with
              | some W => if hwr : aok W = true then
                  match behaviorsOf θ O' Rs defs cfg md with
                  | some ⟨sp, hs, hS, hp, hi⟩ => claim (P := _ ∧ _) ⟨wholds W hwr, wspec W hwr hs hS hp hi⟩ s!"{line} as written"
                  | none => claim (wholds W hwr) s!"{line} as written"
                else line
              | none => line
            s!"{line} where it holds"
          -- of the property's meaning, where `tsemOk?` covers it; and of the
          -- specification's, where it covers that too
          if ht : tsemOk? md.c θ O' Rs defs false e then
            let tholds := fun r h hx => pick_holds (A := A₀)
              (model_property_holds_tsem.{0} hsub hw hmd hord hok hspec (r := r) (x := x) h hx) hu hf ha ht
            let line := if hc : md.constraints.isEmpty ∧ md.actionConstraints.isEmpty then
              claim (P := _ ∧ _) ⟨tholds, fun r h hx => lasso_of (pick_violated (A := A₀) (model_property_violated_tsem.{0}
                (hcon := List.isEmpty_iff.1 hc.1) (hacon := List.isEmpty_iff.1 hc.2) hsub hw hmd hord hok hspec
                (r := r) (x := x) h hx) hu hf ha) ht⟩ s!"{out} (tsem)"
            else claim tholds s!"{out} (tsem)"
            match hs : cfg.spec with
            | some sp =>
              if hS : tsemOk? md.c θ O' Rs defs true (.name sp) then
                let sholds := fun r h hx => pick_holds (A := A₀) (model_property_holds_spec.{0} hsub hw hmd hord hok hspec
                  (r := r) (x := x) h hx hs) hu hf ha ht hS
                -- and of the behaviors of the specification as `tsem` reads it, where `behaviorsOf` finds it
                let tsholds := fun r h hx => fun (hp : initPlain? md = true) (hi : initStateOk? defs md = true) =>
                  pick_holds (A := A₀) (model_property_holds_tsem_spec.{0} hsub hw hmd hord hok hspec (r := r) (x := x) h hx hs hS hp hi) hu hf ha ht
                if hc : md.constraints.isEmpty ∧ md.actionConstraints.isEmpty then
                  if hi : initPlain? md then
                    let viol := fun r h hx => lasso_of (lasso_of (lasso_of (pick_violated (A := A₀)
                      (model_property_violated_spec.{0} (hcon := List.isEmpty_iff.1 hc.1)
                        (hacon := List.isEmpty_iff.1 hc.2) hsub hw hmd hord hok hspec (r := r) (x := x) h hx hs)
                      hu hf ha) ht) hS) hi
                    if hg : initStateOk? defs md then
                      claim (P := (_ ∧ _) ∧ _) ⟨⟨sholds, viol⟩, fun r h hx => tsholds r h hx hi hg⟩ s!"{out} (tsem, spec)"
                    else claim (P := _ ∧ _) ⟨sholds, viol⟩ s!"{out} (tsem, spec)"
                  else line
                else if hg : initPlain? md = true ∧ initStateOk? defs md = true then
                  claim (P := _ ∧ _) ⟨sholds, fun r h hx => tsholds r h hx hg.1 hg.2⟩ s!"{out} (tsem, spec)"
                else claim sholds s!"{out} (tsem, spec)"
              else line
            | none => line
          else out
        | some (e', ρ) =>
          -- where an instance's marked `ENABLED` is in an atom of the formula, under a connective or by the name of a definition
          match hfaM : (md.fairness.foldl .and f).atoms.find?
              (fun a => !(valsOk? Rs a.2 && propAtomMOk? θ O' Rs m.vars defs a.2 a.1)) with
          | none =>
            let hu : ∀ e', (x, e') ∈ md.properties → e' = e := fun e' he' => (hprops x e' he').trans (hprops x e hxe).symm
            let ha := (Ltl.All_of_find hfaM).imp fun a h => by simpa using h
            let A₀ : Formula → Prop := fun f' => (md.fairness.foldl .and f').All fun a => valsOk? Rs a.2 = true ∧
              propAtomMOk? θ O' Rs m.vars defs a.2 a.1 = true
            let holds := fun r h hx => pick_calm (A := A₀)
              (model_property_holds_modelM.{0} hsub hw hmd hord hok hspec (r := r) (x := x) h hx) hu hf ha
            if hc : md.constraints.isEmpty ∧ md.actionConstraints.isEmpty then
              claim (P := _ ∧ _) ⟨holds, fun r h hx => pick_violated (A := A₀) (model_property_violated_modelM.{0}
                (hcon := List.isEmpty_iff.1 hc.1) (hacon := List.isEmpty_iff.1 hc.2) hsub hw hmd hord hok hspec
                (r := r) (x := x) h hx) hu hf ha⟩ s!"property {x} proved"
            else s!"{claim holds s!"property {x} proved"} where it holds"
          | some _ => s!"property {x} not proved: " ++
            if valsOk? Rs ρ then s!"{shortly (atomWhy θ defs O' Rs e')} is not of the fragment"
            else "a value it is evaluated with is not of the fragment"
      | .error (.undef why) | .error (.undefBool why) | .error (.unknown why) => s!"property {x} not proved: {why}"
      -- `F -+-> G`, as `While.solve` answers it
      match While.arrow md.c 100 [] e with
      | some ([], f, g) =>
        -- where `G` holds of the specification, as a property of its own does, whatever `F` is
        let viaG := match hp : While.propertyHolds md g with
          | .ok true =>
            match hG : toLtl md.c [] false g 0 Calm.assumed with
            | .ok G =>
              match hfa : (md.fairness.foldl .and G).atoms.find?
                  (fun a => !(valsOk? Rs a.2 && propAtomOk? θ O' Rs m.vars defs a.2 a.1)) with
              | none =>
                if ht : tsemOk? md.c θ O' Rs defs false g then
                  claim (model_whilePlus_of_property.{0} hsub hw hmd hord hok hspec (f := f) hp hG
                    ((Ltl.All_of_find hfa).imp fun a h => by simpa using h) ht)
                    s!"property {x} proved (tsem)"
                else old
              | some _ => old
            | .error _ => old
          | _ => old
        match hck : While.check md [] f g with
        | .ok .holds =>
          if hwk : whileOk? md.c θ O' Rs defs f g then
            claim (fun r h => model_whilePlus_holds.{0} hsub hw hmd hord hok hspec (r := r) h hck hwk)
              s!"property {x} proved (tsem)"
          else viaG
        | .ok (.violated ..) =>
          if hwk : whileOk? md.c θ O' Rs defs f g then
            if hfa : (md.fairness.foldl Ltl.and Ltl.tt).atoms.all
                (fun a => valsOk? Rs a.2 && propAtomOk? θ O' Rs m.vars defs a.2 a.1) then
              claim ((model_whilePlus_violated.{0} hsub hw hmd hord hok hspec hck hwk).imp fun _ hn =>
                hn (Ltl.All_of_atoms fun a ha => by simpa using List.all_eq_true.1 hfa a ha))
                s!"property {x} proved (tsem)"
            else old
          else old
        | .error _ => viaG
      | _ => old

/-- Of each line `ref trace` prints of `trace` (with no universe),
whether a theorem says it is right in every model of TLAPS's axioms:
whether it is a behavior (`model_trace_behaves`, `model_trace_wrong`),
the first state each invariant is false of (`model_trace_invariant`),
and of a lasso, whether it is one (`model_trace_lasso`) and its
fairness and properties (`model_trace_sat`); one line each, and of the
module as written where the theorems' premises hold of `m₀`. -/
def traceProofReport (mods₀ : List Module) (m₀ : Module) (Ns : List _root_.String) (O : List (_root_.String × _root_.String))
    (m : Module) (cfg : Config) (w : World) (hw : mkWorld m cfg = .ok w) (md : Ref.Model)
    (hmd : mkModel m cfg none = .ok md) (trace : List State) (loopTo : Option _root_.Nat) : List _root_.String :=
  match hf : fragmentOf? m cfg w md with
  | none => [s!"not proved: {fragmentWhy m cfg w (some md)} is not of the fragment"]
  | some (order, S, Rs) =>
    if htr' : trace.all (fun s => s.plain m.vars && s.canonical && s.apart) then
    let htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true := List.all_eq_true.1 htr'
    let ⟨hsub, hord, hok, hspec⟩ := fragmentOf?_sound hf
    let defs := reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order
    let θ := kindsAt m cfg defs
    let O' := opsOf defs S
    let Γ := constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length
    let W? := written? mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ
    let wok (W : Written mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ) (es : List Expr) :=
      (es ++ modelExprs md).all (writtenOkL? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O)
    let behavior : _root_.String := match hfw : md.firstWrong trace with
      | .error _ => "behavior not proved: ref trace leaves it open"
      | .ok none =>
        let line := claim (model_trace_behaves.{0} hsub hw hmd hord hok hspec htr hfw) "behavior proved"
        match W? with
        | some W => if hwr : wok W [] then claim (written_trace_behaves.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl
            hsub hw hmd hord W.hcs W.hops W.hob W.hlb hok hspec htr hfw (by exact hwr)) s!"{line} as written" else line
        | none => line
      | .ok (some k) =>
        let line := claim (model_trace_wrong.{0} hsub hw hmd hord hok hspec htr (k := k) hfw) "behavior proved"
        match W? with
        | some W => if hwr : wok W [] then claim (written_trace_wrong.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl
            hsub hw hmd hord W.hcs W.hops W.hob W.hlb hok hspec htr (k := k) hfw (by exact hwr)) s!"{line} as written" else line
        | none => line
    let invariants := md.invariants.map fun (x, e) =>
      if hinv : invOk? θ O' Rs defs e then
        match hv : md.firstViolation trace e with
        | .error _ => s!"invariant {x} not proved: ref trace leaves it open"
        | .ok r =>
          let line := claim (model_trace_invariant.{0} hsub hw hmd hord hok hspec htr hinv (r := r) hv)
            s!"invariant {x} proved"
          match W? with
          | some W => if hwr : [e].all (writtenOkL? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O) then
              claim (written_trace_invariant.{0} (θ := θ) (vs := W.vs) (D' := W.D')
              W.hfl hsub hw hmd hord W.hcs W.hops W.hob W.hlb hok hspec htr hinv (r := r) hv (by exact hwr))
              s!"{line} as written" else line
          | none => line
      else s!"invariant {x} not proved: {shortly (atomWhy θ defs O' Rs e)} is not of the fragment"
    -- of a lasso, its `loop`, `fair` and `property` lines
    let lasso : List _root_.String := match loopTo with
      | none => []
      | some j =>
        match hfw : md.firstWrong trace with
        | .ok none =>
          if hj : j < trace.length then
            match hl : md.step (trace[trace.length - 1]'(by omega)) trace[j] with
            | .ok b =>
              let loop := claim (model_trace_lasso.{0} hsub hw hmd hord hok hspec htr hfw hj hl)
                (if b then "loop proved" else "not a lasso proved")
              let loop := match W? with
                | some W => if hwr : wok W [] then claim (written_trace_lasso.{0} (θ := θ) (vs := W.vs) (D' := W.D')
                    W.hfl hsub hw hmd hord W.hcs W.hops W.hob W.hlb hok hspec htr hfw hj hl (by exact hwr)) s!"{loop} as written"
                  else loop
                | none => loop
              if !b then [loop] else
              let line (what : _root_.String) (f : Formula) : _root_.String :=
                match hfa : f.atoms.find? (fun a => !(valsOk? Rs a.2 && propAtomOk? θ O' Rs m.vars defs a.2 a.1)) with
                | some (e, ρ) => s!"{what} not proved: " ++
                  (if valsOk? Rs ρ then s!"{shortly (atomWhy θ defs O' Rs e)} is not of the fragment"
                   else "a value it is evaluated with is not of the fragment")
                | none =>
                  let hfo := (Ltl.All_of_find hfa).imp fun a h => by simpa using h
                  match hs : holdsOnLasso md.atom trace j hj f 0 with
                  | .ok _ =>
                    let line := claim (model_trace_sat.{0} hsub hw hmd hord hok hspec htr hj hfo hs) s!"{what} proved"
                    match W? with
                    | some W =>
                      if hwr : f.atoms.all
                          (writtenAtomOk? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (fun p : _root_.String × Val => p.1)) (W.ops.map (·.1)) O) then
                        claim (written_trace_sat.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord W.hcs W.hops W.hob W.hlb
                          hok hspec htr hj hfo hs (Ltl.All_of_atoms fun a ha => by exact List.all_eq_true.1 hwr a ha)) s!"{line} as written"
                      else line
                    | none => line
                  | .error _ => s!"{what} not proved: ref trace leaves it open"
              let fair := md.fairness.foldl .and .tt
              (loop :: (if md.fairness.isEmpty then [] else [line "fair" fair])) ++
                md.properties.map fun (x, e) => match toLtl md.c [] true e with
                  | .ok f => line s!"property {x}" f
                  | .error _ => s!"property {x} not proved: ref trace leaves it open"
            | .error _ => ["loop not proved: ref trace leaves it open"]
          else ["loop not proved: the trace's loop is past its end"]
        | _ => []
    behavior :: invariants ++ lasso
    else ["not proved: a state of the trace that is not of the module's variables, or a value of it whose functions' arguments = leaves open"]

/-- Of what `ref validate` or `ref next` (`cmd`) prints of `trace`,
whether a theorem says it is right in every model of TLAPS's axioms:
how far the trace follows a behavior (`model_validate_follows`,
`model_validate_none`), or the states a step reaches from its end
(`model_next_follows`, `model_next_all`); and of the module as written
where the theorems' premises hold of `m₀`. -/
def onTraceProofReport (mods₀ : List Module) (m₀ : Module) (Ns : List _root_.String)
    (O : List (_root_.String × _root_.String)) (cmd : _root_.String) (m : Module) (cfg : Config) (w : World)
    (hw : mkWorld m cfg = .ok w) (md : Ref.Model) (hmd : mkModel m cfg none = .ok md) (trace : List Event) :
    List _root_.String :=
  match hf : fragmentOf? m cfg w md with
  | none => [s!"not proved: {fragmentWhy m cfg w (some md)} is not of the fragment"]
  | some (order, S, Rs) =>
    let ⟨hsub, hord, hok, hspec⟩ := fragmentOf?_sound hf
    let defs := reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order
    let θ := kindsAt m cfg defs
    let O' := opsOf defs S
    let Γ := constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length
    let W? := written? mods₀ m₀ Ns O cfg.allSubsts (worldVal? θ O' Rs w fuel) defs Γ
    if hev : eventsOk? m.vars trace then
    if hact : actOk? θ O' Rs md then
    if cmd == "next" then match hr : md.reachedNext trace with
      | .ok ts =>
        let line := claim (P := _ ∧ _) ⟨model_next_follows.{0} hsub hw hmd hord hok hspec hact hev (ts := ts) hr,
          model_next_all.{0} hsub hw hmd hord hok hspec hact hev (ts := ts) hr⟩ "next proved"
        [match W? with
        | some W =>
          if hwr : (md.next.toList.map (·.1) ++ modelExprs md).all (writtenOkL? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O) then
            claim (P := _ ∧ _) ⟨written_next_follows.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
              W.hcs W.hops W.hob W.hlb hok hspec hact hev (ts := ts) hr (by exact hwr),
              written_next_all.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
              W.hcs W.hops W.hob W.hlb hok hspec hact hev (ts := ts) hr (by exact hwr)⟩ s!"{line} as written"
          else line
        | none => line]
      | .error _ => ["not proved: ref next leaves it open"]
    else match hr : md.followed trace with
      | .ok k =>
        let line := claim (P := _ ∧ _) ⟨model_validate_follows.{0} hsub hw hmd hord hok hspec hact hev (c := k) hr,
          model_validate_none.{0} hsub hw hmd hord hok hspec hact hev (c := k) hr⟩
          (if k == trace.length then "behavior proved" else s!"not a behavior {k + 1} proved")
        [match W? with
        | some W =>
          if hwr : (md.next.toList.map (·.1) ++ modelExprs md).all (writtenOkL? mods₀ m₀ W.fm W.D'' ((Γ ++ W.vs).map (·.1)) (W.ops.map (·.1)) O) then
            claim (P := _ ∧ _) ⟨written_validate_follows.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd
              hord W.hcs W.hops W.hob W.hlb hok hspec hact hev (c := k) hr (by exact hwr),
              written_validate_none.{0} (θ := θ) (vs := W.vs) (D' := W.D') W.hfl hsub hw hmd hord
              W.hcs W.hops W.hob W.hlb hok hspec hact hev (c := k) hr (by exact hwr)⟩ s!"{line} as written"
          else line
        | none => line]
      | .error _ => ["not proved: ref validate leaves it open"]
    else ["not proved: the next-state action is not of the fragment"]
    else ["not proved: a value of the trace whose functions' arguments = leaves open"]

end Manyanlib.Ref.Spec.Model
