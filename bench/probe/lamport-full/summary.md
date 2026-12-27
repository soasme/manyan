# LamportMutex_proofs slow steps: trace summary


## TypeCorrect_12_24_35

(💥️ = node threw, ✅️ = ok, ❌️ = failed; top-level theorem/wrapper nodes excluded from rankings)

Total: 692.26 s (trace file trace_TypeCorrect_12_24_35.txt, 81273 lines). Source in LP.lean lines 22039-22044.

```lean
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_35 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_31 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_35 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK»]) | tla_bounded 2000000 (unfold_defs [«lookup_Clock», «lookup_Message», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 2000000 (unfold_defs [«lookup_Clock», «lookup_Message», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 2000000 (tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK»])) | sorry
```

### Top 15 nodes by inclusive time

| incl s | self s | class | where | text (first 200 chars) |
|---|---|---|---|---|
| 691.85 | 0.00 | Elab.definition.value | line in trace file 16 | `✅️ LamportMutexproofs.TypeCorrect_12_24_35` |
| 691.84 | 0.00 | Elab.step | line in trace file 17 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK] at *; tla_rigid; tla_close h) ` |
| 691.84 | 0.00 | Elab.step | line in trace file 31 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK] at *; tla_rigid; tla_close h) ` |
| 691.84 | 0.00 | Elab.step | line in trace file 45 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK] at *; tla_rigid; tla_close h) ` |
| 691.84 | 0.00 | Elab.step | line in trace file 59 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro` |
| 691.84 | 0.00 | Elab.step | line in trace file 72 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro` |
| 691.84 | 0.47 | Elab.step | line in trace file 85 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro` |
| 277.19 | 0.00 | Elab.step | line in trace file 80399 | `💥️ (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]))` |
| 277.19 | 0.00 | Elab.step | line in trace file 80401 | `💥️ (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]))` |
| 277.19 | 0.00 | Elab.step | line in trace file 80403 | `💥️ (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK]))` |
| 277.19 | 0.00 | Elab.step | line in trace file 80405 | `💥️ intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK])` |
| 277.19 | 0.00 | Elab.step | line in trace file 80407 | `💥️ intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK])` |
| 277.19 | 0.00 | Elab.step | line in trace file 80409 | `💥️ tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK])` |
| 277.19 | 0.00 | Elab.step | line in trace file 80411 | `💥️ (tla [lookup_Clock, lookup_Message, lookup_TypeOK])` |
| 277.19 | 0.00 | Elab.step | line in trace file 80412 | `💥️ (tla [lookup_Clock, lookup_Message, lookup_TypeOK])` |

### Top 15 nodes by self time (inclusive minus direct children)

| incl s | self s | class | where | text (first 200 chars) |
|---|---|---|---|---|
| 269.54 | 269.54 | Elab.step | line in trace file 81204 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 172.81 | 172.81 | Elab.step | line in trace file 903 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 64.57 | 64.57 | Elab.step | line in trace file 40153 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 12.15 | 12.15 | Elab.step | line in trace file 833 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 9.74 | 9.74 | Elab.step | line in trace file 79259 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 5.29 | 5.29 | Elab.step | line in trace file 79328 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 2.69 | 2.69 | Meta.Tactic.simp.discharge | line in trace file 79839 | `✅️ _uniq.53115441 discharge ❌️ ((((M.holds (M.isAFcn (?s "clock")) ∧ M.DOMAIN (?s "clock") = e✝⁶ ∧ ∀ (x : U), M.holds (M.mem x e✝⁶) → (∃ z, M.fapply (?s "clock") x = M.ofInt z ∧ 0 ≤ z) ∧ ¬M.fapply (?s` |
| 2.66 | 2.66 | Meta.Tactic.simp.discharge | line in trace file 80024 | `✅️ _uniq.53115441 discharge ❌️ ((((M.holds (M.isAFcn (?s "clock")) ∧ M.DOMAIN (?s "clock") = e✝⁶ ∧ ∀ (x : U), M.holds (M.mem x e✝⁶) → (∃ z, M.fapply (?s "clock") x = M.ofInt z ∧ 0 ≤ z) ∧ ¬M.fapply (?s` |
| 2.61 | 2.61 | Meta.Tactic.simp.discharge | line in trace file 79654 | `✅️ _uniq.53115441 discharge ❌️ ((((M.holds (M.isAFcn (?s "clock")) ∧ M.DOMAIN (?s "clock") = e✝⁶ ∧ ∀ (x : U), M.holds (M.mem x e✝⁶) → (∃ z, M.fapply (?s "clock") x = M.ofInt z ∧ 0 ≤ z) ∧ ¬M.fapply (?s` |
| 2.22 | 2.22 | Elab.step | line in trace file 452 | `✅️ simp (config✝ := { failIfUnchanged✝ := false✝ }) only [not_eq_TRUE✝, conj_eq_TRUE✝, disj_eq_TRUE✝, imp_eq_TRUE✝, eq_eq_TRUE✝, not_eq_FALSE✝, conj_eq_FALSE✝, disj_eq_FALSE✝, imp_eq_FALSE✝, eq_eq_FAL` |
| 2.05 | 2.05 | Elab.step | line in trace file 81070 | `✅️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 1.80 | 1.80 | Elab.step | line in trace file 80796 | `✅️ simp (config✝ := { failIfUnchanged✝ := false✝ }) only [not_eq_TRUE✝, conj_eq_TRUE✝, disj_eq_TRUE✝, imp_eq_TRUE✝, eq_eq_TRUE✝, not_eq_FALSE✝, conj_eq_FALSE✝, disj_eq_FALSE✝, imp_eq_FALSE✝, eq_eq_FAL` |
| 1.71 | 1.71 | Elab.step | line in trace file 79001 | `✅️ simp (config✝ := { failIfUnchanged✝ := false✝ }) only [not_eq_TRUE✝, conj_eq_TRUE✝, disj_eq_TRUE✝, imp_eq_TRUE✝, eq_eq_TRUE✝, not_eq_FALSE✝, conj_eq_FALSE✝, disj_eq_FALSE✝, imp_eq_FALSE✝, eq_eq_FAL` |
| 1.64 | 1.64 | Elab.step | line in trace file 40213 | `✅️ simp (config✝ := { decide✝ := true✝ }) only [↓Model.den_record✝, ↓Model.den_recordSet✝, Valid, Model.den, Model.denList, Model.denArgs, List.lookup, List.map, String.reduceBEq, ite_true, ite_false,` |
| 1.63 | 1.63 | Meta.isDefEq | line in trace file 75978 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |


## TypeCorrect_12_24_34

(💥️ = node threw, ✅️ = ok, ❌️ = failed; top-level theorem/wrapper nodes excluded from rankings)

Total: 151.27 s (trace file trace_TypeCorrect_12_24_34.txt, 40474 lines). Source in LP.lean lines 22031-22037.

```lean
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_34 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_31 { cur := s, nxt := t }))
    (h_TypeCorrect_12_24_33 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_33 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_34 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_Clock», «lookup_ReqMessage», «lookup_TypeOK»]) | tla_bounded 2000000 (unfold_defs [«lookup_Clock», «lookup_ReqMessage», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_31 s t; have := h_TypeCorrect_12_24_33 s t; tla_bounded 2000000 (unfold_defs [«lookup_Clock», «lookup_ReqMessage», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_31 s t; have := h_TypeCorrect_12_24_33 s t; tla_bounded 2000000 (tla [«lookup_Clock», «lookup_ReqMessage», «lookup_TypeOK»])) | sorry
```

### Top 15 nodes by inclusive time

| incl s | self s | class | where | text (first 200 chars) |
|---|---|---|---|---|
| 151.25 | 0.00 | Elab.definition.value | line in trace file 18 | `❌️ LamportMutexproofs.TypeCorrect_12_24_34` |
| 151.25 | 0.00 | Elab.step | line in trace file 19 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_ReqMessage, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_clo` |
| 151.25 | 0.00 | Elab.step | line in trace file 33 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_ReqMessage, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_clo` |
| 151.25 | 0.00 | Elab.step | line in trace file 47 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_ReqMessage, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_clo` |
| 151.25 | 0.00 | Elab.step | line in trace file 61 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_ReqMessage, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h) \| ` |
| 151.25 | 0.00 | Elab.step | line in trace file 75 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_ReqMessage, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h) \| ` |
| 151.25 | 0.00 | Elab.step | line in trace file 89 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_ReqMessage, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h) \| ` |
| 87.51 | 0.00 | Elab.step | line in trace file 1551 | `✅️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 87.51 | 0.00 | Elab.step | line in trace file 1554 | `✅️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 87.51 | 0.00 | Elab.step | line in trace file 1557 | `✅️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 87.51 | 0.00 | Elab.step | line in trace file 1560 | `✅️ (unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 87.51 | 0.00 | Elab.step | line in trace file 1562 | `✅️ (unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 87.51 | 0.00 | Elab.step | line in trace file 1564 | `✅️ (unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 87.51 | 0.00 | Elab.step | line in trace file 1566 | `✅️ unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h` |
| 87.51 | 0.00 | Elab.step | line in trace file 1569 | `✅️ unfold_defs [lookup_Clock, lookup_ReqMessage, lookup_TypeOK] at *; tla_rigid; tla_close h` |

### Top 15 nodes by self time (inclusive minus direct children)

| incl s | self s | class | where | text (first 200 chars) |
|---|---|---|---|---|
| 18.56 | 18.56 | Elab.step | line in trace file 1509 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 13.14 | 13.14 | Elab.step | line in trace file 664 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 12.49 | 12.49 | Elab.step | line in trace file 594 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 10.51 | 10.51 | Elab.step | line in trace file 40417 | `✅️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 9.38 | 9.38 | Meta.Tactic.simp.discharge | line in trace file 1006 | `✅️ h_TypeCorrect_12_24_31 discharge ❌️ ((((M.holds (M.isAFcn (?s "clock")) ∧ M.DOMAIN (?s "clock") = f✝⁵ { cur := ?s, nxt := s } ∧ ∀ (x : U), M.holds (M.mem x (f✝⁵ { cur := ?s, nxt := s })) → (∃ z, M.` |
| 5.34 | 5.34 | Elab.step | line in trace file 40307 | `✅️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 2.97 | 2.97 | Elab.step | line in trace file 457 | `✅️ simp (config✝ := { failIfUnchanged✝ := false✝ }) only [not_eq_TRUE✝, conj_eq_TRUE✝, disj_eq_TRUE✝, imp_eq_TRUE✝, eq_eq_TRUE✝, not_eq_FALSE✝, conj_eq_FALSE✝, disj_eq_FALSE✝, imp_eq_FALSE✝, eq_eq_FAL` |
| 2.52 | 2.52 | Meta.Tactic.simp.discharge | line in trace file 1244 | `💥️ h_TypeCorrect_12_24_31 discharge ❌️ ((((M.holds (M.isAFcn (?s "clock")) ∧ M.DOMAIN (?s "clock") = f✝⁵ { cur := ?s, nxt := s } ∧ ∀ (x : U), M.holds (M.mem x (f✝⁵ { cur := ?s, nxt := s })) → (∃ z, M.` |
| 5.52 | 2.52 | Elab.step | line in trace file 1760 | `💥️ exact congrArg✝ (fun f✝ => some✝ (?m✝ f✝)) (funext✝ fun _ => rfl✝)` |
| 2.31 | 2.31 | Elab.step | line in trace file 40183 | `✅️ simp (config✝ := { failIfUnchanged✝ := false✝ }) only [not_eq_TRUE✝, conj_eq_TRUE✝, disj_eq_TRUE✝, imp_eq_TRUE✝, eq_eq_TRUE✝, not_eq_FALSE✝, conj_eq_FALSE✝, disj_eq_FALSE✝, imp_eq_FALSE✝, eq_eq_FAL` |
| 18.11 | 2.26 | Elab.step | line in trace file 40206 | `✅️ all_goals first \| tla_frame \| tla_finish h \| ( simp only [forall_eq_or_imp✝, forall_eq✝] at * tla_close h) \| tla_choose h \| tla_bounded 200000(` |
| 58.67 | 2.05 | Elab.step | line in trace file 483 | `💥️ all_goals first \| tla_frame \| tla_finish h \| ( simp only [forall_eq_or_imp✝, forall_eq✝] at * tla_close h) \| tla_choose h \| tla_bounded 200000( update_apply✝ h])` |
| 1.57 | 1.57 | Meta.isDefEq | line in trace file 16069 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.53 | 1.53 | Meta.isDefEq | line in trace file 21194 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.51 | 1.51 | Meta.isDefEq | line in trace file 18711 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |


## TypeCorrect_12_23

(💥️ = node threw, ✅️ = ok, ❌️ = failed; top-level theorem/wrapper nodes excluded from rankings)

Total: 109.02 s (trace file trace_TypeCorrect_12_23.txt, 33962 lines). Source in LP.lean lines 22004-22008.

```lean
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_23 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_23 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Exit»]) | tla_bounded 2000000 (unfold_defs [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Exit»] at *; tla_rigid; tla_close h) | tla_capped (intro s t; have := (BroadcastType_steps M c h hA) s t; tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Exit», «lookup_Broadcast»]) | sorry
```

### Top 15 nodes by inclusive time

| incl s | self s | class | where | text (first 200 chars) |
|---|---|---|---|---|
| 108.99 | 0.01 | Elab.definition.value | line in trace file 14 | `✅️ LamportMutexproofs.TypeCorrect_12_23` |
| 108.99 | 0.00 | Elab.step | line in trace file 15 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *` |
| 108.99 | 0.00 | Elab.step | line in trace file 27 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *` |
| 108.99 | 0.00 | Elab.step | line in trace file 39 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *` |
| 108.99 | 0.00 | Elab.step | line in trace file 51 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_ri` |
| 108.99 | 0.00 | Elab.step | line in trace file 62 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_ri` |
| 108.99 | 0.00 | Elab.step | line in trace file 73 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_ri` |
| 91.46 | 0.00 | Elab.step | line in trace file 575 | `💥️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_rigid; tla_close h)` |
| 91.46 | 0.00 | Elab.step | line in trace file 578 | `💥️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_rigid; tla_close h)` |
| 91.46 | 0.00 | Elab.step | line in trace file 581 | `💥️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_rigid; tla_close h)` |
| 91.46 | 0.00 | Elab.step | line in trace file 584 | `💥️ (unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_rigid; tla_close h)` |
| 91.46 | 0.00 | Elab.step | line in trace file 587 | `💥️ (unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_rigid; tla_close h)` |
| 91.46 | 0.00 | Elab.step | line in trace file 590 | `💥️ (unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_rigid; tla_close h)` |
| 91.46 | 0.00 | Elab.step | line in trace file 593 | `💥️ unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_rigid; tla_close h` |
| 91.46 | 0.00 | Elab.step | line in trace file 596 | `💥️ unfold_defs [lookup_Clock, lookup_Message, lookup_TypeOK, lookup_Exit] at *; tla_rigid; tla_close h` |

### Top 15 nodes by self time (inclusive minus direct children)

| incl s | self s | class | where | text (first 200 chars) |
|---|---|---|---|---|
| 30.28 | 30.28 | Elab.step | line in trace file 32896 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 2.98 | 2.98 | Elab.step | line in trace file 33876 | `✅️ simp_all (config := { decide := true }) only [cond_ite, holds_not, holds_conj, holds_disj, holds_eq, addint_ofInt h, subint_ofInt h, multint_ofInt h, div_ofInt h, mod_ofInt h, ofInt_eq_iff h, holds` |
| 2.77 | 2.77 | Elab.step | line in trace file 33914 | `✅️ simp_all (config := { decide := true }) only [cond_ite, holds_not, holds_conj, holds_disj, holds_eq, addint_ofInt h, subint_ofInt h, multint_ofInt h, div_ofInt h, mod_ofInt h, ofInt_eq_iff h, holds` |
| 2.49 | 2.49 | Elab.step | line in trace file 33184 | `✅️ simp (config✝ := { decide✝ := true✝ }) only [↓Model.den_record✝, ↓Model.den_recordSet✝, Valid, Model.den, Model.denList, Model.denArgs, List.lookup, List.map, String.reduceBEq, ite_true, ite_false,` |
| 33.94 | 1.97 | Elab.step | line in trace file 32752 | `💥️ all_goals first \| tla_frame \| tla_finish h \| ( simp only [forall_eq_or_imp✝, forall_eq✝] at * tla_close h) \| tla_choose h \| tla_bounded 200000(` |
| 1.76 | 1.76 | Elab.step | line in trace file 561 | `💥️ first \| tla_grind h \| ( tla_diag h { failIfUnchanged✝ := false✝ }) only [holds_not✝, holds_conj✝, holds_disj✝, holds_eq✝, Model.notin✝] at * tla_grind h) \| tla_arith h \| tla_lo h \| ( tla_branch all` |
| 1.58 | 1.58 | Meta.isDefEq | line in trace file 32201 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.55 | 1.55 | Meta.isDefEq | line in trace file 30169 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.54 | 1.54 | Meta.isDefEq | line in trace file 25772 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.53 | 1.53 | Meta.isDefEq | line in trace file 27804 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.53 | 1.53 | Meta.isDefEq | line in trace file 16978 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.51 | 1.51 | Meta.isDefEq | line in trace file 21375 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.50 | 1.50 | Meta.isDefEq | line in trace file 23407 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 1.50 | 1.50 | Meta.isDefEq | line in trace file 19010 | `❌️ M.op "\\/" (List.map (fun x => x x✝) (M.denList (("p", Meaning.exp fun x => M.Choice fun x => M.eq ((fun m u => M.den (("p", Meaning.exp fun x => u) :: S M c) (Expr.op "\\/" [Expr.op "\\/" [Expr.op` |
| 7.66 | 1.49 | Elab.step | line in trace file 33597 | `💥️ first \| tla_grind h \| ( tla_diag h { failIfUnchanged✝ := false✝ }) only [holds_not✝, holds_conj✝, holds_disj✝, holds_eq✝, Model.notin✝] at * tla_grind h) \| tla_arith h \| tla_lo h \| ( tla_branch all` |


## TypeCorrect_12_24_qed

(💥️ = node threw, ✅️ = ok, ❌️ = failed; top-level theorem/wrapper nodes excluded from rankings)

Total: 274.12 s (trace file trace_TypeCorrect_12_24_qed.txt, 85807 lines). Source in LP.lean lines 22053-22060.

```lean
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_34 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_34 { cur := s, nxt := t }))
    (h_TypeCorrect_12_24_35 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_35 { cur := s, nxt := t }))
    (h_TypeCorrect_12_24_36 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_36 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_qed { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_Clock», «lookup_TypeOK»]) | tla_bounded 2000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_34 s t; have := h_TypeCorrect_12_24_35 s t; have := h_TypeCorrect_12_24_36 s t; tla_bounded 2000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_34 s t; have := h_TypeCorrect_12_24_35 s t; have := h_TypeCorrect_12_24_36 s t; tla_bounded 2000000 (tla [«lookup_Clock», «lookup_TypeOK»])) | sorry
```

### Top 15 nodes by inclusive time

| incl s | self s | class | where | text (first 200 chars) |
|---|---|---|---|---|
| 274.09 | 0.01 | Elab.definition.value | line in trace file 19 | `✅️ LamportMutexproofs.TypeCorrect_12_24_qed` |
| 274.08 | 0.00 | Elab.step | line in trace file 20 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro s t; have := h_TypeCorr` |
| 274.08 | 0.00 | Elab.step | line in trace file 32 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro s t; have := h_TypeCorr` |
| 274.08 | 0.00 | Elab.step | line in trace file 44 | `✅️ or_open first \| tla_bounded 2000000(tla [lookup_Clock, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro s t; have := h_TypeCorr` |
| 274.08 | 0.00 | Elab.step | line in trace file 56 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro s t; have := h_TypeCorrect_12_2` |
| 274.08 | 0.00 | Elab.step | line in trace file 67 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro s t; have := h_TypeCorrect_12_2` |
| 274.08 | 0.00 | Elab.step | line in trace file 78 | `✅️ first \| tla_bounded 2000000(tla [lookup_Clock, lookup_TypeOK]) \| tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h) \| (intro s t; have := h_TypeCorrect_12_2` |
| 108.45 | 0.00 | Elab.step | line in trace file 1592 | `💥️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 108.45 | 0.00 | Elab.step | line in trace file 1594 | `💥️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 108.45 | 0.00 | Elab.step | line in trace file 1596 | `💥️ tla_bounded 2000000(unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 108.45 | 0.00 | Elab.step | line in trace file 1598 | `💥️ (unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 108.45 | 0.00 | Elab.step | line in trace file 1600 | `💥️ (unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 108.45 | 0.00 | Elab.step | line in trace file 1602 | `💥️ (unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h)` |
| 108.45 | 0.00 | Elab.step | line in trace file 1604 | `💥️ unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h` |
| 108.45 | 0.00 | Elab.step | line in trace file 1606 | `💥️ unfold_defs [lookup_Clock, lookup_TypeOK] at *; tla_rigid; tla_close h` |

### Top 15 nodes by self time (inclusive minus direct children)

| incl s | self s | class | where | text (first 200 chars) |
|---|---|---|---|---|
| 11.89 | 11.89 | Meta.Tactic.simp.discharge | line in trace file 85523 | `💥️ h_TypeCorrect_12_24_36 discharge ❌️ ((((M.holds (M.isAFcn (s "clock")) ∧ M.DOMAIN (s "clock") = f✝⁴ { cur := s, nxt := t } ∧ ∀ (x : U), M.holds (M.mem x (f✝⁴ { cur := s, nxt := t })) → (∃ z, M.fapp` |
| 9.93 | 9.93 | Elab.step | line in trace file 85134 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 9.42 | 9.42 | Meta.Tactic.simp.discharge | line in trace file 1111 | `✅️ h_TypeCorrect_12_24_36 discharge ❌️ ((((M.holds (M.isAFcn (s✝ "clock")) ∧ M.DOMAIN (s✝ "clock") = f✝⁴ { cur := s✝, nxt := t✝ } ∧ ∀ (x : U), M.holds (M.mem x (f✝⁴ { cur := s✝, nxt := t✝ })) → (∃ z, ` |
| 7.86 | 7.86 | Elab.step | line in trace file 769 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 10.95 | 5.99 | Elab.step | line in trace file 43127 | `💥️ simp_all (config := { decide := true }) only [cond_ite, holds_not, holds_conj, holds_disj, holds_eq, addint_ofInt h, subint_ofInt h, multint_ofInt h, div_ofInt h, mod_ofInt h, ofInt_eq_iff h, holds` |
| 5.74 | 5.74 | Elab.step | line in trace file 85050 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 5.14 | 5.14 | Elab.step | line in trace file 699 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 5.09 | 5.09 | Elab.step | line in trace file 42453 | `✅️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 4.92 | 4.92 | Elab.step | line in trace file 84776 | `✅️ simp (config✝ := { failIfUnchanged✝ := false✝ }) only [not_eq_TRUE✝, conj_eq_TRUE✝, disj_eq_TRUE✝, imp_eq_TRUE✝, eq_eq_TRUE✝, not_eq_FALSE✝, conj_eq_FALSE✝, disj_eq_FALSE✝, imp_eq_FALSE✝, eq_eq_FAL` |
| 4.38 | 4.38 | Elab.step | line in trace file 42783 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 4.33 | 4.33 | Elab.step | line in trace file 83395 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 4.05 | 4.05 | Meta.Tactic.simp.discharge | line in trace file 84047 | `✅️ this discharge ❌️ ((((M.holds (M.isAFcn (s "clock")) ∧ M.DOMAIN (s "clock") = e✝⁴ ∧ ∀ (x : U), M.holds (M.mem x e✝⁴) → (∃ z, M.fapply (s "clock") x = M.ofInt z ∧ 0 ≤ z) ∧ ¬M.fapply (s "clock") x = ` |
| 3.91 | 3.91 | Elab.step | line in trace file 42850 | `💥️ grind (splits✝ := 64) [holds_mem_intvl'✝ h, str_inj✝ h, ofInt_inj✝ h, tuple_apply_one✝ h, tuple_apply_two✝ h, isAFcn_record✝ h, DOMAIN_record✝ h, holds_mem_enum✝ h, holds_mem_union✝ h, holds_subset` |
| 3.75 | 3.75 | Elab.step | line in trace file 41779 | `✅️ simp (config✝ := { failIfUnchanged✝ := false✝ }) only [not_eq_TRUE✝, conj_eq_TRUE✝, disj_eq_TRUE✝, imp_eq_TRUE✝, eq_eq_TRUE✝, not_eq_FALSE✝, conj_eq_FALSE✝, disj_eq_FALSE✝, imp_eq_FALSE✝, eq_eq_FAL` |
| 3.74 | 3.74 | Elab.step | line in trace file 82221 | `✅️ simp (config✝ := { failIfUnchanged✝ := false✝ }) only [not_eq_TRUE✝, conj_eq_TRUE✝, disj_eq_TRUE✝, imp_eq_TRUE✝, eq_eq_TRUE✝, not_eq_FALSE✝, conj_eq_FALSE✝, disj_eq_FALSE✝, imp_eq_FALSE✝, eq_eq_FAL` |

# Run

base origin/lean-fast bec1044ebeac98551a17ccaf0462126c27bf5e74; 15 GiB RAM, 4 cores; `lean -M 8192 -DElab.async=false` under `timeout 3000`: wall 3000.1 s, maxRSS 5206468 kB, exit 124 (cap hit in BasicInvariant_12_21_3a region, after TypeCorrect_12_24_qed finished at 274.1 s).


# Time per alternative of the `first | ...` in each step (depth-16 Elab.step children, >=1 s)


## TypeCorrect_12_24_35

- 191.901902 s 💥️ `tla_bounded 2000000(tla [lookup_Clock, lookup_Message, lookup_TypeOK])`
- 132.947486 s 💥️ `tla_bounded`
- 89.332875 s 💥️ `(intro s t; have := h_TypeCorrect_12_24_31 s t;`
- 277.186489 s 💥️ `(intro s t; have := h_TypeCorrect_12_24_31 s t;`

## TypeCorrect_12_24_34

- 63.736936 s 💥️ `tla_bounded 2000000(tla [lookup_Clock, lookup_ReqMessage, lookup_TypeOK])`
- 87.511324 s ✅️ `tla_bounded`

## TypeCorrect_12_23

- 5.348457 s 💥️ `tla_bounded`
- 91.455565 s 💥️ `tla_bounded`
- 12.182471 s 💥️ `tla_capped`

## TypeCorrect_12_24_qed

- 31.596921 s 💥️ `tla_bounded 2000000(tla [lookup_Clock, lookup_TypeOK])`
- 108.450868 s 💥️ `tla_bounded`
- 94.994807 s 💥️ `(intro s t; have := h_TypeCorrect_12_24_34 s t;`
- 39.035178 s 💥️ `(intro s t; have := h_TypeCorrect_12_24_34 s t;`
