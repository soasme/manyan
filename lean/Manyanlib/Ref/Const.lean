import Manyanlib.Ref.Walk

/-!
# Constants evaluate alike in every state

An expression of constant level (`Ctx.constLevel`: no variable, prime,
`ENABLED` or `UNCHANGED`, only `IF`, the strict built-ins and
definitions of the same) has the same answer in every state.
-/
namespace Manyanlib.Ref

theorem mapM_congr {α β} {f g : α → M β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self,
      mapM_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem tie_const (O : Oracle) (w : World) : ∀ n m ρ e, (tie O w n).constLevel m ρ e = true →
    ∀ σ1 σ2, (tie O w n).ev σ1 ρ e = (tie O w n).ev σ2 ρ e := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m
    induction m with
    | zero => intro ρ e h; simp [Ctx.constLevel] at h
    | succ m ihm =>
      intro ρ e h σ1 σ2
      have hc : (tie O w (n + 1)).constLevel = (tie O w n).constLevel := Ctx.constLevel_w (by rw [tie_w, tie_w])
      rw [hc] at h
      show Val.canon <$> (tie O w n).eval σ1 ρ e = Val.canon <$> (tie O w n).eval σ2 ρ e
      congr 1
      cases e with
      | bool | int | str => rfl
      | name x =>
        unfold Ctx.eval
        dsimp only
        unfold Ctx.constLevel at h
        cases hx : (tie O w n).lookup ρ x with
        | none =>
          simp only [hx] at h ⊢
          have : x ∉ (tie O w n).w.vars := by simp at h; exact h.1
          simp [this]
        | some b =>
          rw [hx] at h
          cases b with
          | val => rfl
          | expr d ρ' => exact ih m ρ' d h σ1 σ2
          | op ps d ρ' =>
            cases ps with
            | nil => exact ih m ρ' d h σ1 σ2
            | cons => simp at h
      | op o args =>
        unfold Ctx.eval
        dsimp only
        unfold Ctx.constLevel at h
        unfold Ctx.op Ctx.op.strictOp
        cases hx : (tie O w n).lookup ρ o with
        | some b =>
          rw [hx] at h
          cases b with
          | op ps d ρ' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            simp only [h.1.1.1, bne_self_eq_false, Bool.false_eq_true, ite_false]
            exact ih m _ d h.1.1.2 σ1 σ2
          | _ => simp at h
        | none =>
          rw [hx] at h
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          have ha : ∀ a ∈ args, ∀ σ1 σ2, (tie O w n).ev σ1 ρ a = (tie O w n).ev σ2 ρ a :=
            fun a ha => ih m ρ a (h.2 a ha)
          have hmap : args.mapM (fun a => operand o ((tie O w n).ev σ1 ρ a)) =
              args.mapM (fun a => operand o ((tie O w n).ev σ2 ρ a)) :=
            mapM_congr fun a hm => by rw [ha a hm σ1 σ2]
          have ho := h.1
          simp only [hmap]
          have hσ : ∀ a ∈ args, (tie O w n).ev σ1 ρ a = (tie O w n).ev σ2 ρ a := fun a h => ha a h σ1 σ2
          have hin : (o == "$in") = false := by
            cases e : (o == "$in")
            · rfl
            · simp only [beq_iff_eq] at e; subst e; simp [Ctx.strictOps] at ho
          split <;> (try contradiction)
          · split
            · rw [hσ _ (by simp)]
              congr 1; funext g; split <;> exact hσ _ (by simp)
            · simp only [hin, Bool.false_eq_true, ↓reduceIte]
          all_goals split <;> first | rfl | (simp [Ctx.strictOps] at ho; done) |
            (simp (disch := simp) only [hσ])
      | _ => simp [Ctx.constLevel] at h

/-- `Ctx.constLevel`, records and sets of records of constant level too. -/
def Ctx.constE (c : Ctx) : Nat → Env → Expr → Bool
  | 0, _, _ => false
  | _ + 1, _, .bool _ | _ + 1, _, .int _ | _ + 1, _, .str _ => true
  | n + 1, ρ, .name x => match c.lookup ρ x with
    | none => !c.w.vars.contains x && ["Nat", "Int", "STRING", "BOOLEAN"].contains x
    | some (.val _) => true
    | some (.expr d ρ') | some (.op [] d ρ') => c.constE n ρ' d
    | some (.op ..) => false
  | n + 1, ρ, .op o args => match c.lookup ρ o with
    | some (.op ps d ρ') => ps.length == args.length && c.constE n (ps.zip (args.map (c.arg ρ)) ++ ρ') d
    | some _ => false
    | none => (o == "IF" || Ctx.strictOps.contains o) && args.all (c.constE n ρ)
  | n + 1, ρ, .record fs | n + 1, ρ, .recordSet fs => fs.all fun p => c.constE n ρ p.2
  | _ + 1, _, _ => false

theorem Ctx.constE_w {c1 c2 : Ctx} (hw : c1.w = c2.w) : c1.constE = c2.constE := by
  have l : c1.lookup = c2.lookup := by funext ρ x; unfold Ctx.lookup; rw [hw]
  have a : c1.arg = c2.arg := by funext ρ e; unfold Ctx.arg; rw [hw]
  funext n
  induction n with
  | zero => funext ρ e; cases e <;> rfl
  | succ n ih => funext ρ e; cases e <;> simp only [Ctx.constE, l, a, hw, ih]

theorem tie_constE (O : Oracle) (w : World) : ∀ n m ρ e, (tie O w n).constE m ρ e = true →
    ∀ σ1 σ2, (tie O w n).ev σ1 ρ e = (tie O w n).ev σ2 ρ e := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m
    induction m with
    | zero => intro ρ e h; simp [Ctx.constE] at h
    | succ m ihm =>
      intro ρ e h σ1 σ2
      have hc : (tie O w (n + 1)).constE = (tie O w n).constE := Ctx.constE_w (by rw [tie_w, tie_w])
      rw [hc] at h
      show Val.canon <$> (tie O w n).eval σ1 ρ e = Val.canon <$> (tie O w n).eval σ2 ρ e
      congr 1
      cases e with
      | bool | int | str => rfl
      | name x =>
        unfold Ctx.eval
        dsimp only
        unfold Ctx.constE at h
        cases hx : (tie O w n).lookup ρ x with
        | none =>
          simp only [hx] at h ⊢
          have : x ∉ (tie O w n).w.vars := by simp at h; exact h.1
          simp [this]
        | some b =>
          rw [hx] at h
          cases b with
          | val => rfl
          | expr d ρ' => exact ih m ρ' d h σ1 σ2
          | op ps d ρ' =>
            cases ps with
            | nil => exact ih m ρ' d h σ1 σ2
            | cons => simp at h
      | op o args =>
        unfold Ctx.eval
        dsimp only
        unfold Ctx.constE at h
        unfold Ctx.op Ctx.op.strictOp
        cases hx : (tie O w n).lookup ρ o with
        | some b =>
          rw [hx] at h
          cases b with
          | op ps d ρ' =>
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
            simp only [h.1, bne_self_eq_false, Bool.false_eq_true, ite_false]
            exact ih m _ d h.2 σ1 σ2
          | _ => simp at h
        | none =>
          rw [hx] at h
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          have ha : ∀ a ∈ args, ∀ σ1 σ2, (tie O w n).ev σ1 ρ a = (tie O w n).ev σ2 ρ a :=
            fun a ha => ih m ρ a (h.2 a ha)
          have hmap : args.mapM (fun a => operand o ((tie O w n).ev σ1 ρ a)) =
              args.mapM (fun a => operand o ((tie O w n).ev σ2 ρ a)) :=
            mapM_congr fun a hm => by rw [ha a hm σ1 σ2]
          have ho := h.1
          simp only [hmap]
          have hσ : ∀ a ∈ args, (tie O w n).ev σ1 ρ a = (tie O w n).ev σ2 ρ a := fun a h => ha a h σ1 σ2
          have hin : (o == "$in") = false := by
            cases e : (o == "$in")
            · rfl
            · simp only [beq_iff_eq] at e; subst e; simp [Ctx.strictOps] at ho
          split <;> (try contradiction)
          · split
            · rw [hσ _ (by simp)]
              congr 1; funext g; split <;> exact hσ _ (by simp)
            · simp only [hin, Bool.false_eq_true, ↓reduceIte]
          all_goals split <;> first | rfl | (simp [Ctx.strictOps] at ho; done) |
            (simp (disch := simp) only [hσ])
      | record fs =>
        unfold Ctx.eval
        dsimp only
        unfold Ctx.constE at h
        simp only [List.all_eq_true] at h
        refine congrArg (fun x => x >>= _) (mapM_congr fun p hp => ?_)
        obtain ⟨f, e⟩ := p
        dsimp only
        rw [ih m ρ e (h _ hp) σ1 σ2]
      | recordSet fs =>
        unfold Ctx.eval
        dsimp only
        unfold Ctx.constE at h
        simp only [List.all_eq_true] at h
        refine congrArg (fun x => x >>= _) (mapM_congr fun p hp => ?_)
        obtain ⟨f, e⟩ := p
        dsimp only
        rw [ih m ρ e (h _ hp) σ1 σ2]
      | _ => simp [Ctx.constE] at h

end Manyanlib.Ref
