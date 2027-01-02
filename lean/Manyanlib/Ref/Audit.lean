import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Manyanlib.Ref.Check
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl
import Manyanlib.Ref.Spec.ToLtlSet
import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Diamond
import Manyanlib.Ref.Spec.Inline
import Manyanlib.Ref.Spec.Prune
import Manyanlib.Ref.Spec.Splice
import Manyanlib.Ref.Spec.Try
import Manyanlib.Ref.Spec.Agree
import Manyanlib.Ref.Spec.TwinMod
import Manyanlib.Ref.Spec.JoinExample
import Manyanlib.Ref.Spec.Unread
-- imported by the files of `manyan-sem prove`; not by Proof.lean, whose importers index a `trace[..]`
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Blind
import Manyanlib.Ref.Sound
import Manyanlib.Ref.Choice
import Manyanlib.Ref.Canon
import Manyanlib.Ref.Lazy
import Manyanlib.Ref.Mono
import Manyanlib.Ref.Ext
import Manyanlib.Ref.Twin
import Manyanlib.Ref.Fragment
import Manyanlib.Ref.Behavior
import Manyanlib.Ref.GenComplete
import Manyanlib.Ref.Tableau
import Manyanlib.Ref.Spec.Frame
import Manyanlib.Ref.Spec.LazyWalk
import Manyanlib.Ref.Spec.LazyFcn
import Manyanlib.Ref.Graph
import Manyanlib.Ref.OpenCheck
import Manyanlib.Ref.Seqs
import Manyanlib.Ref.Sets
import Manyanlib.Ref.Fcns
import Manyanlib.Ref.Enabled
import Manyanlib.Ref.Ints
import Manyanlib.Ref.Validate
import Manyanlib.Ref.Spec.Models
import Manyanlib.Ref.Spec.Fresh
import Manyanlib.Ref.Spec.Apart
import Manyanlib.Ref.Spec.Count
import Manyanlib.Ref.Spec.Undefined
import Manyanlib.Ref.Spec.PtlBox
import Manyanlib.Ref.Spec.Den
import Manyanlib.Ref.Spec.Flatten
import Manyanlib.Ref.Spec.Order
import Manyanlib.Ref.Spec.InstanceFlat
import Manyanlib.Ref.Spec.Instances
import Manyanlib.Ref.Spec.FlatCheck
import Manyanlib.Ref.Spec.Written
import Manyanlib.Ref.Spec.Sets
import Manyanlib.Ref.Spec.Rep
import Manyanlib.Ref.Spec.Peano
import Manyanlib.Ref.Spec.Arith
import Manyanlib.Ref.Spec.Tuples
import Manyanlib.Ref.Spec.Equal
import Manyanlib.Ref.Spec.Correct
import Manyanlib.Ref.Spec.SetVal
import Manyanlib.Ref.Spec.SetValue
import Manyanlib.Ref.Spec.FcnLazy
import Manyanlib.Ref.Spec.PartRep
import Manyanlib.Ref.Spec.PartLazy
import Manyanlib.Ref.Spec.Module
import Manyanlib.Ref.Spec.Verdict
import Manyanlib.Ref.Spec.Uniq
import Manyanlib.Ref.Spec.UniqModule
import Manyanlib.Ref.Spec.Complete
import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.TemporalRun
import Manyanlib.Ref.Spec.Bridge
import Manyanlib.Ref.Spec.MonoAssume
import Manyanlib.Ref.Spec.MonoNeg
import Manyanlib.Ref.Spec.OpenRun
import Manyanlib.Ref.Modules
import Manyanlib.Ref.Temporal
import Manyanlib.Ref.Spec.Recursive
import Manyanlib.Ref.Spec.TypeRows
import Manyanlib.Ref.Spec.Laws
import Manyanlib.Ref.Spec.Pointwise
import Manyanlib.Ref.Spec.OnePoint
import Manyanlib.Ref.Spec.OnePointValue

/-!
# What is proved, and on what

The headline theorems, each to be read in full: the statements are what
a reader trusts, the proofs what Lean checks. `#assert_axioms` fails the
build if one rests on more than Lean's three axioms (`propext`,
`Classical.choice`, `Quot.sound`): a `sorry`, `native_decide` or
`implemented_by` anywhere beneath it would add one.
-/

open Lean Elab Command in
/-- Fails unless the theorem rests only on `propext`, `Classical.choice`
and `Quot.sound`. -/
elab "#assert_axioms " ids:ident+ : command => do
  for id in ids do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
    unless bad.isEmpty do throwErrorAt id "{n} rests on {bad.toList}"

namespace Manyanlib.Ref

-- The definition: answers agree across oracles and depths (`Manyanlib/Ref/Sound.lean`, `Manyanlib/Ref/Mono.lean`).
#assert_axioms sem_agree sem_mono
-- What `ref` runs is `tie`: `tieFast` only skips work whose answer is decided, and looks names up in tables (`Manyanlib/Ref/Fast.lean`).
#assert_axioms tie_fast canon_fast
-- A model's context is `tie`'s, its definitions of constant level evaluated once, as TLC does (`Manyanlib/Ref/Check.lean`).
#assert_axioms modelCtx_fast
-- Instance flattening reads what reaches an `ENABLED` once for an instance's definitions (`Manyanlib/Ref/Syntax.lean`).
#assert_axioms reaching_fast instEnabledAll_fast
-- The states an action allows are `Gen.states`', its operators' definitions looked up in a table (`Manyanlib/Ref/Check.lean`).
#assert_axioms Gen.states_fast genStates_fast
-- A step is checked along the part of the action that gave it first, `TRUE` there `TRUE` (`Manyanlib/Ref/Guide.lean`).
#assert_axioms chk_sound Gen.statesP_fsts Model.steps_guided modelLow_fast
-- Two values of one shape in order, compared deep enough, are `=` where they are the same value.
#assert_axioms equal_shape
-- `X \in SUBSET S` of sets in order of one shape is `X` a sublist of `S`, without the subsets of `S`.
#assert_axioms member_subsets
-- `g \in [S -> T]` of sets and a function in order of one shape is `g`'s keys `S` and its values in `T`,
-- without the functions.
#assert_axioms member_funs
-- An answer at a next state enumeration has unfinished is the answer once it is whole (`Manyanlib/Ref/Ext.lean`).
#assert_axioms sem_ext
-- Enumeration gives exactly the states an action or initial predicate allows (`Manyanlib/Ref/GenComplete.lean`).
#assert_axioms states_complete genStates_complete Model.steps_iff Model.initStates_iff Model.moves_iff
-- `=` and `CHOOSE` on values written differently (`Manyanlib/Ref/Choice.lean`, `Manyanlib/Ref/Canon.lean`).
#assert_axioms eqSound_tie choose_eq computed_eq canon_feq plain_inj
-- `=` of sets of different sizes, whatever TLA⁺ leaves open of their members.
#assert_axioms Ctx.equal_sound pigeon Fits.functional
-- The search finds each reachable state at its least depth (`Manyanlib/Ref/Behavior.lean`).
#assert_axioms Sys.behaves_iff explore_sound explore_least explore_complete exploreFast_eq
#assert_axioms firstBad_some firstBad_none searched_inj Model.explore_eq
-- So does a search cut short, of the levels it has.
#assert_axioms exploreTo_sound exploreTo_complete exploreTo_least exploreToFast_eq
-- Traces and lassos, and temporal formulas on them.
#assert_axioms accepts_behaves lasso_behaves holdsOnLasso_iff holdsOnLasso_sat wf_iff sf_iff
-- A violation `ref model` reports is shown by a fair behavior (`Manyanlib/Ref/Check.lean`).
#assert_axioms Model.validate_sound
-- The tableau's steps: a behavior satisfying a formula meets one of its ways, step after step (`Manyanlib/Ref/Tableau.lean`).
#assert_axioms number_spec expand_complete tableau_first tableau_next
-- Where the search of the tableau's product finds no fair cycle, and what it built checks, no behavior satisfies the formula.
#assert_axioms tableau_none satisfiable_none
-- `F -+-> G` of safety forms: where `While.check` says holds, it holds of every behavior of the specification
-- in every model, as `Spec.Model.WhilePlus` (`Manyanlib/Ref/Open.lean`) defines it, `F` and `G` read as `tsem`
-- reads them; where violated, a fair behavior does not satisfy it; where `whileOk?` covers them
-- (`Manyanlib/Ref/Spec/OpenRun.lean`).
#assert_axioms While.whileBy_of_closed While.not_whileBy While.parts_toLtl Spec.Model.parts_tsem
#assert_axioms Spec.Model.whilePlus_holds_model Spec.Model.whilePlus_violated_model
#assert_axioms Spec.Model.model_whilePlus_holds Spec.Model.model_whilePlus_violated
-- A run of the system the search explores is a path of the graph of its levels (`Manyanlib/Ref/Graph.lean`).
#assert_axioms graph_path Model.violatedIn_false
-- The states `ref model` counts are the reachable states, each once.
#assert_axioms explore_nodup Model.states_exact
-- The states outside the constraints are the initial states and steps they rule out.
#assert_axioms Model.outside_exact
-- An invariant reported violated is false at a state the search found.
#assert_axioms Model.check_invariant Model.check_invariant_witness
-- A deadlock reported is a state found from which the action allows no step.
#assert_axioms Model.check_deadlock
-- So are those reported of the levels of a cut search.
#assert_axioms Model.cut_invariant Model.cut_deadlock
-- A search not cut is the whole one: the verdict read off it is `Model.check`'s.
#assert_axioms Model.check_of_exploreTo
-- What `ref model` prints with no universe (`Model.answer`): the whole search's verdict, or errors it reports.
#assert_axioms Model.answer_whole Model.answer_cut
-- A property reported to hold has no fair violating run.
#assert_axioms Model.check_prop Model.check_property Model.check_holds
-- A property reported violated: a state or step TLC checks as it finds it violates it, or a lasso `validate`
-- accepts.
#assert_axioms tlcParts_sat Ltl.boxes_sat boxViolates_true Model.violatedIn_true Model.check_violated
-- Sets kept unevaluated and their twins (`Manyanlib/Ref/Lazy.lean`, `Manyanlib/Ref/Twin.lean`, `Manyanlib/Ref/Fragment.lean`).
#assert_axioms sameMembers_of_eq mem_agree equal_twin apply_twin choose_twins
#assert_axioms Frag.mono Fits.eq_good Frag.good Frag.twins
-- Sequences as the Sequences module defines them, by domain and application (`Manyanlib/Ref/Seqs.lean`).
#assert_axioms app_tuple seq?_tuple len_tuple domain_tuple head_tuple tail_tuple append_tuple concat_tuple subseq_tuple
-- Sets as TLA⁺ defines them, where `=` is `Val.feq` (`Manyanlib/Ref/Sets.lean`).
#assert_axioms Ctx.mkSet_sound Ctx.cup_mem Ctx.cap_mem Ctx.diff_mem Ctx.card_mkSet Ctx.card_cup_single Ctx.subseteq_iff Ctx.subset_mem Ctx.union_mem
-- Functions and ENABLED as TLA⁺ defines them (`Manyanlib/Ref/Fcns.lean`, `Manyanlib/Ref/Enabled.lean`).
#assert_axioms Ctx.mkFcn_sound fcn_app fcn_app_elem except_domain except_app enabled_sem
-- Integers as the Integers module defines them (`Manyanlib/Ref/Ints.lean`).
#assert_axioms divmod arith_int pow_int range_mem
-- A part of a temporal formula of constant level, which `toLtl` folds, is the same in every state (`Manyanlib/Ref/Const.lean`).
#assert_axioms tie_const
-- `WF` and `SF` as `toLtl` writes them are Specifying Systems' (`Manyanlib/Ref/Temporal.lean`).
#assert_axioms wf_logic sf_logic
-- The built-ins' denotations are those of the standard modules' own definitions (`Manyanlib/Ref/Modules.lean`).
#assert_axioms len_def head_def tail_def append_def concat_def seq_def range_def div_def mod_def order_defs neg_def cardinality_def card_recurs isFiniteSet_def
-- -validateTrace's search finds as many of a trace's states as some behavior has (`Manyanlib/Ref/Validate.lean`).
#assert_axioms levels_ne traceNext_out traceNext_in reach_follows trace_inj follows_found Model.followed_iff Model.reachedNext_iff

-- The trusted core, TLAPS's object logic (`Manyanlib/Ref/Spec/Logic.lean`): its connectives, quantifiers and `{}` as Isabelle/TLA+ proves them (`Manyanlib/Ref/Spec/Facts.lean`).
#assert_axioms Spec.Model.holds_eq Spec.Model.holds_not Spec.Model.holds_conj Spec.Model.holds_Ex Spec.Model.holds_All Spec.Model.emptysetEmpty
-- It has a model, of sets built in Lean (`Manyanlib/Ref/Spec/ZF.lean`, `Manyanlib/Ref/Spec/Models.lean`): its axioms are consistent.
#assert_axioms Spec.consistent
-- The verdicts' theorems take model values `Fresh`, each itself only and no other value, as TLC has them;
-- that model has such model values (`Manyanlib/Ref/Spec/Fresh.lean`), so the premise is not empty.
#assert_axioms Spec.fresh_exists
-- No model tells apart every two values ref does (`""` is `<<>>`), so no theorem takes that: a value it
-- reads is one every model has, a function's arguments `=` finds apart (`Manyanlib/Ref/Spec/Apart.lean`, `Manyanlib/Ref/Spec/Equal.lean`).
#assert_axioms Spec.Model.not_all_wf Spec.Model.wf_of_apart Spec.Model.ModOk.wf
-- Each state ref enumerates, and each of a run its search finds, has values every model has
-- (`Manyanlib/Ref/Spec/Complete.lean`).
#assert_axioms Spec.Model.genStates_ok Spec.Model.run_ok
-- Where `=` finds each two states the search counts apart, they are distinct states in every model, so
-- the count is the number of distinct states there (`Manyanlib/Ref/Spec/Count.lean`).
#assert_axioms Spec.Model.stateOf_ne Spec.Model.nodup_stateOf Spec.Model.states_distinct
-- Where ref says `undefined`, the axioms leave the value open: of `<<>>[n]`, two models of them differ
-- (`Manyanlib/Ref/Spec/Undefined.lean`).
#assert_axioms Spec.apply_open
-- `[]` is `default` at one moment, so `[]p ⟹ p` follows from no axiom: a model has `[]FALSE` true
-- (`Manyanlib/Ref/Spec/PtlBox.lean`).
#assert_axioms Spec.box_open
-- Pairs, `\cup` and enumerated sets in every model (`Manyanlib/Ref/Spec/Sets.lean`).
#assert_axioms Spec.Model.ext Spec.Model.holds_mem_upair Spec.Model.holds_mem_union Spec.Model.holds_mem_enum Spec.Model.enum_eq_iff
-- What ref finds equal is equal in every model (`Manyanlib/Ref/Spec/Rep.lean`).
#assert_axioms Spec.Model.feq_sound
-- What Integers.thy chooses satisfies the extended Peano axioms in every model (`Manyanlib/Ref/Spec/Peano.lean`).
#assert_axioms Spec.Model.peano
-- Distinct integers are distinct, and `+`, `-`, `*`, `<=`, `\\div`, `%` of numerals are Lean's, in every model
-- (`Manyanlib/Ref/Spec/Peano.lean`, `Manyanlib/Ref/Spec/Arith.lean`).
#assert_axioms Spec.Model.ofInt_inj Spec.Model.primrec_ofInt Spec.Model.addint_ofInt Spec.Model.subint_ofInt Spec.Model.multint_ofInt Spec.Model.leq_ofInt Spec.Model.div_ofInt Spec.Model.mod_ofInt
-- `<<a1, ..., an>>` is the function on 1..n to its elements; different tuples and strings differ (`Manyanlib/Ref/Spec/Tuples.lean`).
#assert_axioms Spec.Model.tuple_eq Spec.Model.Len_seqOf Spec.Model.tuple_inj Spec.Model.str_inj
-- Where ref's `=` and `\in` an enumerated set answer, every model agrees (`Manyanlib/Ref/Spec/Equal.lean`).
#assert_axioms Spec.Model.eq_sound Spec.Model.mem_sound
-- Where ref's evaluator gives a value of an expression of the fragment `Core`, every model agrees (`Manyanlib/Ref/Spec/Correct.lean`).
#assert_axioms Spec.Model.canon_sound Spec.Model.ev_sound Spec.Model.sem_sound
#assert_axioms Spec.Model.recfcn_rep Spec.Model.recfcn_app Spec.Model.app_agree Spec.Model.isFinite_rep
#assert_axioms Spec.Model.selectOf_seq Spec.Model.select_rep Spec.Model.preludeScope_select
-- A recursive function over `Nat` by strong recursion, `IF x < c THEN a ELSE b` with `f` applied at `x - j`, `1 <= j <= c`
-- (`fib`); `IF x = 0` is `c = 1` (`natRec_fix`).
#assert_axioms Spec.Model.natRecK_fix Spec.Model.natRec_fix Spec.Model.den_pred Spec.Model.natRec_rep Spec.Model.natRec_eval
-- Two functions that apply each other, `f1[n \in Nat] == f2[n]` before `f2[y \in Nat] == IF y = 0 THEN a ELSE b` (or `IF y < c`),
-- `f1` applied in `a` and `b` only at `y - j`, `1 <= j <= c`: the run `knot` of `Den.lean` has a function that satisfies both
-- definitions (`fixRun_exists`), each run of a module that applies its own definitions is of operators, or that pair
-- (`span_runs`, `runsBy_conn`; `Manyanlib/Ref/Spec/FixRun.lean`).
#assert_axioms Spec.Model.fixRun_exists Spec.Model.fixData_exists Spec.Model.runsBy_conn Spec.Model.span_runs
-- Of a set expression (`SetE`: `Nat`, `Int`, `SUBSET`, `Seq`, `[A -> B]`, `\X`, record sets, `\cup`, `\cap`, `\`), what ref gives,
-- enumerated or kept unevaluated, stands for the set (`Manyanlib/Ref/Spec/Lazy.lean`, `Manyanlib/Ref/Spec/Correct.lean`).
#assert_axioms Spec.Model.memRep_filter Spec.Model.ev_set_sound Spec.Model.subseteq_memRep Spec.Model.cup_setRep Spec.Model.cap_setRep Spec.Model.setminus_setRep Spec.Model.subset_setRep Spec.Model.seq_setRep Spec.Model.funSet_setRep Spec.Model.product_setRep Spec.Model.recordSet_setRep
-- `Cardinality` of n distinct elements is n, as FiniteSets defines it by a recursive function, and `a ^ b` the power
-- `CHOOSE`n; ref's of an enumerated set is (`Manyanlib/Ref/Spec/Card.lean`, `Manyanlib/Ref/Spec/Lazy.lean`).
#assert_axioms Spec.Model.card_enum Spec.Model.card_rep Spec.Model.powOf_ofInt Spec.Model.powOf_ofInt_neg Spec.Model.pow_rep
-- Of Sets.tla's `Cardinality`, an operator constant of `CardinalityAxiom`: `{}` and each `{m}` are finite, of cardinality 0 and 1,
-- and a finite set of cardinality 0 is `{}`, as TLAPS's CardinalityZero and CardinalityOne say (`Manyanlib/Ref/Spec/CardAxiom.lean`).
#assert_axioms Spec.Model.card_zero Spec.Model.card_one
-- A set ref keeps unevaluated and marks infinite is infinite in every model, so not `IsFiniteSet`; `Cardinality` and
-- `IsFiniteSet` of a set expression are as ref has them (`Manyanlib/Ref/Spec/Lazy.lean`, `Manyanlib/Ref/Spec/Correct.lean`).
#assert_axioms Spec.Model.not_isFinite Spec.Model.infinite_of_manyProduct Spec.Model.infinite_setminus Spec.Model.infinite_Seq Spec.Model.infinite_String Spec.Model.preSet_rep Spec.Model.SetE.denArgs
-- `den` reads of its scope only the names an expression mentions (`Manyanlib/Ref/Spec/Module.lean`).
#assert_axioms Spec.Model.den_agree
-- What ref gives an expression of the fragment in a module whose definitions mention only those
-- before them, and an operator itself, every model gives it, as `sem` means it in the module
-- (`Manyanlib/Ref/Spec/Module.lean`).
#assert_axioms Spec.Model.module_sound Spec.Model.mkWorld_substs
-- An invariant `ref model` reports violated, of a module and specification of the fragment, the invariant of it
-- or `ENABLED` of it (`InvE`), is false at a state a run of the specification reaches, in every model where the
-- constants are as ref has them (`Manyanlib/Ref/Spec/Complete.lean`).
-- `InvE` has also `a \/ b` of a side `a` ref has no value for, `(CHOOSE x : P) \in S` or `\notin` of a `CHOOSE` over all values
-- that `unbind?` does not read as bounded (`OpenE`), and an atom `b`, and the name of a definition that is one: whatever `S` is,
-- ref has no value for `a` (`ev_open`), so where it finds the disjunction TRUE it is `b` that it finds TRUE
-- (`connective_or_open`), and every model has the disjunction TRUE (`orOpen_den`, used by `invE_den`).
#assert_axioms Spec.Model.ev_open Spec.Model.connective_or_open Spec.Model.orOpen_den
#assert_axioms Spec.Model.ModOk.lookup_def Spec.Model.invariant_den
#assert_axioms Spec.Model.invariant_violated
-- An invariant `ref model` reports not violated holds at every state of every behavior of the specification, in
-- every model where the constants are as ref has them: each state a model allows, ref enumerates, of ref's values
-- (`Manyanlib/Ref/Spec/Complete.lean`; `Model.check_invariant_holds`, of ref's search, in `Manyanlib/Ref/Graph.lean`).
#assert_axioms Model.check_invariant_holds Spec.Model.states_M Spec.Model.genStates_M Spec.Model.invariant_holds
-- A deadlock `ref model` reports is a state a run reaches from which no model allows a step; where it reports
-- none, every model allows a step from each state of each behavior (`Manyanlib/Ref/Spec/Complete.lean`).
#assert_axioms Model.explore_reachable Model.check_no_deadlock Spec.Model.run_sound Spec.Model.behavior_reached
#assert_axioms Spec.Model.deadlock_reached Spec.Model.deadlock_free
-- `ENABLED A` where ref answers it without a universe is TLAPS's
#assert_axioms Spec.Model.enabled_iff
-- Taking `ENABLED`'s oracle away only removes answers: where `sem` answers in a world with no universe and no `enabled`,
-- it answers alike in any world alike but for them; so what a world's names stand for (`EnvRep`) its oracle-free
-- `w₀`'s do (`Manyanlib/Ref/Blind.lean`). And `w.enabled = enabledAt (tie Oracle.exec w₀ k)`, `ENABLED A` of the
-- fragment in an environment as `EnvRep` has it, is what `den` has it mean (`Manyanlib/Ref/Spec/Complete.lean`, `EnabledOk`).
#assert_axioms sem_blind sem_blind_ok app_blind_ok Spec.Model.EnvRep.blind
#assert_axioms Spec.Model.enabled_rep Spec.Model.enabledOk_oracle Spec.Model.enabledOk_blind Spec.Model.EnvRep.raise
-- A recursive function's `FcnRep` at a depth holds at every greater one, from the data `EnvRep.fcn` keeps; so does an environment
-- with no recursive operator (`Manyanlib/Ref/Spec/Fragment.lean`, `LazyFcn.lean`).
#assert_axioms Spec.Model.FcnRep.raise Spec.Model.EnvRep.raiseFcn Spec.Model.FcnRep.raise_sound Spec.Model.EnvRep.raise_sound
-- Two scopes `DefsRep` relates to a module, at any depths, look up alike each name whose definition reads no recursive or
-- hidden one. An environment `EnvRep` builds where `A \cdot B` is read beside a recursive operator (`Kinds.cdotU`) is carried
-- to any depth with each name its operands may mention (`Kinds.ag`) meaning the same: `EnvRep.raise_unread`
-- (`Manyanlib/Ref/Spec/Unread.lean`), from what `ModOk` asks of the module's definitions (`ModOk.modClean`).
#assert_axioms Spec.Model.EnvRep.raise_unread Spec.Model.ModOk.modClean
#assert_axioms Spec.Model.DefsRep.lookup_unread Spec.Model.DefsRep.den_unread Spec.Model.DefsRep.entry_expr Spec.Model.DefsRep.entry_op
-- `ENABLED A` an instance marks, where ref answers it so, is Specifying Systems' `I!(ENABLED A)` (`atomIn`)
#assert_axioms Spec.Model.enabledAt_marked
-- `A \cdot B` of a step, where ref answers it from the states `A` allows (`cdotBy`), is what `den` has it mean: some
-- state of any values that `A` allows from the first and `B` allows to the last (`Manyanlib/Ref/Spec/Complete.lean`);
-- and the states it enumerates for it are exactly those it allows (`allows_cdot`, `states_complete`).
#assert_axioms Spec.Model.cdot_rep Spec.Model.cdotOk_oracle Spec.Model.cdotOk_world allows_cdot
-- Each behavior a model allows is a run of ref's search, and a property ref reports holds holds of it
-- (`Manyanlib/Ref/Spec/Complete.lean`).
#assert_axioms Spec.Model.reached Spec.Model.behavior_run Spec.Model.property_holds_model
#assert_axioms Spec.Model.atom_holds Spec.Model.propAtom_holds Spec.Model.property_violated_model
-- Checkers of the fragment answer true only of its expressions (`Manyanlib/Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.atomOk?_sound Spec.Model.propAtomOk?_sound Spec.Model.invOk?_sound Spec.Model.core?_sound Spec.Model.setE?_sound Spec.Model.predOnly?_sound Spec.Model.natRecOk?_sound
#assert_axioms Spec.Model.mentions?_complete Spec.Model.laterOk?_sound Spec.Model.modOk?_sound Spec.Model.specOk?_sound
-- An invariant `ref model` reports violated, of a configuration giving constants values, where the checkers find
-- the module and what it checks of the fragment, is false at a state a run of the specification reaches
-- (`Manyanlib/Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.mkModel_ctx Spec.Model.constsOf_eq Spec.Model.reorder_lookup Spec.Model.DefsRep.congr Spec.Model.model_invariant_violated
-- An invariant `ref model` reports not violated, of such a configuration, holds at every state
-- of every behavior of the specification (`Manyanlib/Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.model_world Spec.Model.model_invariant_holds
-- The same of deadlock, the next-state action of the fragment too (`Manyanlib/Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.nextOk?_sound Spec.Model.model_deadlock_reached Spec.Model.model_deadlock_free
#assert_axioms Spec.Model.model_property_holds_model
#assert_axioms Spec.Model.model_property_violated_model
-- Where an instance's marked `ENABLED` is in an atom, under `~`, `/\`, `\/`, `=>` and `<=>`, under a bounded `\A` or
-- `\E` over an enumerated set, or by the name of a definition that is one or names one, or is such a quantifier
-- (`atomK` follows names as deep as the module has definitions, `atomM`; `PropAtomM`, `InvM`), a property ref reports,
-- and an invariant, are as `atomM` reads them, in every model (`Manyanlib/Ref/Spec/Complete.lean`, `Decide.lean`).
#assert_axioms Spec.Model.markedBelow_congr Spec.Model.atomK_congr Spec.Model.quantM_rep Spec.Model.PropAtomK.congr
#assert_axioms Spec.Model.core_def_body Spec.Model.markedBelow_core Spec.Model.markedBelow_atomE Spec.Model.markedBelow_name_atomE
#assert_axioms Spec.Model.atomK_of_clean Spec.Model.atomK_op Spec.Model.propAtomK_den Spec.Model.propAtomM_holds
#assert_axioms Spec.Model.propertyM_holds_model Spec.Model.propertyM_violated_model Spec.Model.invariantM_den
#assert_axioms Spec.Model.invariantM_holds Spec.Model.invariantM_violated
#assert_axioms Spec.Model.propAtomKOk?_sound Spec.Model.propAtomMOk?_sound Spec.Model.invMOk?_sound
-- A call of an operator whose body is an instance's marked `ENABLED`, with arguments of the fragment, is read as
-- `callAtom` has it (§17.8: `I!G(a, b)` is `G` with the instance's substitution, its parameters bound to `a` and `b`,
-- not substituted again): `markedCall_core` says the fragment has no such call, `enabledAt_marked_env` and
-- `enabled_iff_env` that ref's `ENABLED` of the twin, with the parameters bound, is what `den` says of it, and
-- `propCallOk?_sound` that the checker's answer is `PropAtomK.call`; `propAtomK_den` proves the atom. An argument may
-- be a `LAMBDA` of the fragment (`I!P(LAMBDA y : y' = TRUE)`): `arg_argDef` says ref passes it as the operator it is,
-- `markedArgOk?_sound` that the checker's answer is `ArgOk`, and `EnvRep.zipCall` binds it with the twin read where
-- the operator parameters are in scope.
#assert_axioms Spec.Model.markedCall_core Spec.Model.bindParams_denArgs Spec.Model.fragment_holds_env
#assert_axioms Spec.Model.enabled_iff_env Spec.Model.enabledAt_marked_env Spec.Model.propCallOk?_sound
#assert_axioms Spec.Model.arg_argDef Spec.Model.markedArgOk?_sound
#assert_axioms Spec.Model.model_property_holds_modelM Spec.Model.model_property_violated_modelM
#assert_axioms Spec.Model.model_invariant_holdsM Spec.Model.model_invariant_violatedM
-- The same of a property, as `tsem` (`Manyanlib/Ref/Spec/Temporal.lean`) reads it, where `tsemOk?` covers it: the
-- formula `toLtl` writes holds where `tsem` says (`Manyanlib/Ref/Spec/TemporalRun.lean`).
#assert_axioms Spec.Model.toLtl_tden Spec.Model.tscopeOf_wscope Spec.Model.toLtl_tsem
#assert_axioms Spec.Model.model_property_holds_tsem Spec.Model.model_property_violated_tsem
-- Of a SPECIFICATION tsemOk? covers too, the fairness read as tsem reads the specification.
#assert_axioms Spec.Model.model_property_holds_spec Spec.Model.property_violated_model_init
#assert_axioms Spec.Model.model_property_violated_spec
-- And the verdicts of a SPECIFICATION's behaviors, as `tsem` reads it, not of `mkModel`'s parts alone: a behavior of the
-- specification in the model's constraints has the model's initial state and steps (`Manyanlib/Ref/Spec/Bridge.lean`).
#assert_axioms Spec.Model.spec_parts_sat Spec.Model.initState_of_ok Spec.Model.spec_behavior_model
#assert_axioms Spec.Model.model_invariant_holds_spec Spec.Model.model_deadlock_free_spec
#assert_axioms Spec.Model.model_property_holds_model_spec Spec.Model.model_property_holds_tsem_spec
#assert_axioms Spec.Model.written_invariant_holds_spec Spec.Model.written_deadlock_free_spec
#assert_axioms Spec.Model.All_of_foldl_and Spec.Model.written_property_holds_model_spec
-- A run that violates an invariant or deadlocks, with its last state repeated, is the start of a behavior of the
-- specification's safety part.
#assert_axioms Spec.Model.run_safety Spec.Model.model_invariant_violated_prefix Spec.Model.model_deadlock_reached_prefix
-- An assumption `ref model` finds TRUE or FALSE, of such a configuration, is so in every
-- model (`Manyanlib/Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.mkWorld_defs Spec.Model.model_assume_holds
-- The same of an assumption of functions kept unevaluated (applied, `EXCEPT`ed, compared, as `[[i \in Nat |-> [j \in Nat |-> i + j]] EXCEPT ![1][2] = 0][1][3] = 4`), where `lazyE?` reads it
-- and not the fragment (`Manyanlib/Ref/Spec/LazyWalk.lean`); with the soundness of `lazyE?` and the premise of `=` of a function kept
-- unevaluated against one written out.
-- The same of an invariant `lazyE?` reads: functions kept unevaluated, a recursive function over `Nat`
-- (`Manyanlib/Ref/Spec/LazyWalk.lean`).
#assert_axioms Spec.Model.model_invariant_lazy Spec.Model.invariant_holds_lazy Spec.Model.invariant_den_lazy Spec.Model.natRec_lrep
#assert_axioms Spec.Model.model_assume_lazy Spec.Model.lazyE_sound Spec.Model.LRep.eq_fcn Spec.Model.LRep.eq_lazy_ground
-- A set literal, and `UNION` of a set literal of such sets, each with an element whatever its elements are (functions kept
-- unevaluated, sets kept unevaluated), against `{}`: ref writes the value out with an element, and every model has a member
-- of it (`UNION {{[i \in Nat |-> i]}} # {}`).
#assert_axioms Spec.Model.hasE_rep Spec.Model.eq_set_empty
-- A record or a tuple a module defines, whose elements are functions kept unevaluated (`KRep`), applied and read through its name.
#assert_axioms Spec.Model.KRep.canon Spec.Model.KRep.app Spec.Model.record_krep Spec.Model.tuple_krep Spec.Model.lazyE_keyed_rep
#assert_axioms Spec.Model.defsKRep_of_check Spec.Model.defsLRep_lazyDefs Spec.Model.LRep.eq_any Spec.Model.KRep.eq Spec.Model.kOp_krep Spec.Model.KRep.update Spec.Model.keyedF_krep
-- The same where the assumption calls an operator whose arguments are functions kept unevaluated (`At(Id, 3) = 3`, `At(f, k) == f[k]`):
-- the operators `lazyOps` lists, each read at the depths its body reads (`opL?`), are `OpsLRep` by induction over the list,
-- from the operator's meaning in the module's scope (`ModOk.lookup_op`).
#assert_axioms Spec.Model.opsLRep_of_check Spec.Model.ModOk.lookup_op Spec.Model.opsL?_lazyOps
-- Functions whose values are sets (`Sub == [i \in Nat |-> SUBSET {i}]`), applied, `DOMAIN`'d, `EXCEPT`ed and compared, and sets named by
-- a definition, read lazily (`Manyanlib/Ref/Spec/LazyFcn.lean`): `=` of any two values kept unevaluated or not, the definitions
-- as `DefsLRep`, the walk's `topF?`, and the twins of the two headlines above.
#assert_axioms Spec.Model.model_invariant_lazyF Spec.Model.invariant_holds_lazyF Spec.Model.invariant_den_lazyF Spec.Model.model_assume_lazyF
#assert_axioms Spec.Model.topF_rep Spec.Model.eqTop_rep Spec.Model.inTop_rep Spec.Model.domain_setRep Spec.Model.LRep.eq_any
#assert_axioms Spec.Model.defsAll Spec.Model.defsLRep_of_checkF Spec.Model.setFcn_shape Spec.Model.equal_lazySet_lazyFcn
-- The violated half of an invariant it reads: a run ends at a state the invariant is false of.
#assert_axioms Spec.Model.model_invariant_violated_lazyF Spec.Model.invariant_violated_lazyF
-- What `ref trace` says of a trace of states as it checks them, of such a module: a behavior, the first state
-- that is not, the first an invariant is false of, a lasso's loop, fairness and properties, so in every model
-- (`Manyanlib/Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.model_trace_behaves Spec.Model.model_trace_wrong Spec.Model.model_trace_invariant
#assert_axioms Spec.Model.model_trace_lasso Spec.Model.model_trace_sat
-- What `ref validate` says of a trace whose states name some of the variables: its first states a behavior's,
-- as many as it finds, and none one more, each as the trace has it by the model's `=` (`Manyanlib/Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.model_validate_follows Spec.Model.model_validate_none
-- What `ref next` gives after such a trace: each state, and only those, the next of some behavior with the trace's states.
#assert_axioms Spec.Model.model_next_follows Spec.Model.model_next_all
-- What `ref` gives an expression read on standard input, and `same` or not of two.
#assert_axioms Spec.Model.model_value Spec.Model.model_same
-- An unbounded `\E`, `\A` or `CHOOSE` whose body opens with `x \in S` or `x = e` means the quantifier over `S` or `{e}`,
-- in every model of TLAPS's axioms (`Manyanlib/Ref/Spec/Unbound.lean`).
#assert_axioms Spec.Model.den_unbind
-- What `ref proof` reports proved meets those premises; a verdict of a search cut short is covered too.
#assert_axioms Spec.Model.fragmentOf?_sound Model.reports_invariant Model.reports_deadlock
-- What a module means as written (`modSem`, `Manyanlib/Ref/Spec/Instance.lean`): `sem` of its definitions where it has
-- neither EXTENDS nor INSTANCE; of one that extends but has no INSTANCE nor LOCAL, `sem` of ref's flattening of it.
#assert_axioms Spec.Model.modSem_plain Spec.Model.flatten_extends
-- Definitions taken in any order where each mentions only those before it mean the same; renaming names to
-- names that mean the same keeps what an expression means.
#assert_axioms Spec.Model.sem_reorder Spec.Model.den_rename
-- Each `LET` written under a name of its own (`Expr.uniq`) means what it meant, in any scope.
#assert_axioms Spec.Model.den_uniq
-- What `manyan-sem` proves of the module with each `LET` its own name holds of the module as written: of an
-- invariant that holds (`model_invariant_holds_uniq`) and of one it reports violated
-- (`model_invariant_violated_uniq`), where the module is configured by `INIT` and `NEXT`, no definition mentions
-- one after it (`sem_uniq`), and the constants are the renamed module's world's.
#assert_axioms Spec.Model.sem_uniq Spec.Model.model_invariant_holds_uniq Spec.Model.model_invariant_violated_uniq
#assert_axioms Spec.Model.flatten_instances Spec.Model.instance_step
#assert_axioms Spec.Model.flatOk?_sound Spec.Model.nestOk?_sound
#assert_axioms Manyanlib.Ref.Spec.Model.modSem_once
#assert_axioms Manyanlib.Ref.Spec.Model.modSem_inline
#assert_axioms Manyanlib.Ref.Spec.Model.modSem_prune
#assert_axioms Manyanlib.Ref.Spec.Model.modSem_splice
-- §17.8 pinned: an instantiated module's `ENABLED` has primed variables apart from an argument's
#assert_axioms Manyanlib.Ref.Spec.Model.modSem_try
-- ref reads an instance's marked `ENABLED` as the twin's (`twinAgrees` checks the texts agree)
#assert_axioms Manyanlib.Ref.Spec.Model.atomIn_unmark Manyanlib.Ref.Spec.Model.agrees_tryN
-- the twin as an ordinary module: it may stand in for the instantiated one
#assert_axioms Manyanlib.Ref.Spec.Model.modSem_twin
-- what ref reads of an instance's marked `ENABLED` is `modSem`'s, and on `v <- 0`
#assert_axioms Manyanlib.Ref.Spec.Model.atomIn_eq_modSem
#assert_axioms Manyanlib.Ref.Spec.Model.join_moves
#assert_axioms Manyanlib.Ref.Spec.Model.modSem_eq_unmarked
#assert_axioms Manyanlib.Ref.Spec.Model.atomIn_eq_twin
#assert_axioms Manyanlib.Ref.Spec.Model.join_try
#assert_axioms Manyanlib.Ref.Spec.Model.wf_twinned
#assert_axioms Spec.Model.den_agreeF Spec.Model.scopeOf_relF
#assert_axioms Spec.Model.worldVal?_sound Spec.Model.scopeOf_substConsts
#assert_axioms Spec.Model.scopeOf_overConsts Spec.Model.scopeOf_writtenConsts
#assert_axioms Spec.Model.scopeOf_ops Spec.Model.written_ops_in Spec.Model.flatOk?_at Spec.Model.den_lets
#assert_axioms Spec.Model.opOf_fixed Spec.Model.knotFn_fixed Spec.Model.solution_fixed
#assert_axioms Spec.Model.unf?_sound
#assert_axioms Spec.Model.written_invariant_holds Spec.Model.written_invariant_violated
#assert_axioms Spec.Model.written_deadlock_reached Spec.Model.written_deadlock_free
#assert_axioms Spec.Model.written_property_holds_model
#assert_axioms Spec.Model.written_property_violated_model Spec.Model.written_assume_holds
#assert_axioms Spec.Model.written_trace_behaves Spec.Model.written_trace_wrong Spec.Model.written_trace_invariant
#assert_axioms Spec.Model.written_trace_lasso Spec.Model.written_trace_sat
#assert_axioms Spec.Model.written_validate_follows Spec.Model.written_validate_none
#assert_axioms Spec.Model.written_next_follows Spec.Model.written_next_all

-- An expression the rules of `HasTy` give a type, its names of values in theirs, has its value in the type, in
-- every model, wherever `Need` holds (`Manyanlib/Ref/Spec/TypeSound.lean`); the rows of the type standard the
-- rules cover (`Manyanlib/Ref/Spec/TypeRows.lean`).
#assert_axioms Spec.Model.hasTy_sound Spec.Model.std_prelude Spec.rows_typed Spec.fcn2_typed

-- What Specifying Systems says of the operators, true of the definition (`Manyanlib/Ref/Spec/Laws.lean`).
#assert_axioms Spec.Model.law_choose Spec.Model.law_choose_ext Spec.Model.law_choose_none Spec.Model.law_if
#assert_axioms Spec.Model.law_set_ext Spec.Model.law_subseteq Spec.Model.law_subset Spec.Model.law_supseteq
#assert_axioms Spec.Model.law_supset Spec.Model.law_union Spec.Model.law_inter Spec.Model.law_diff
#assert_axioms Spec.Model.law_enum Spec.Model.law_SUBSET Spec.Model.law_UNION Spec.Model.law_app
#assert_axioms Spec.Model.law_domain Spec.Model.law_fcn_ext Spec.Model.law_funcs Spec.Model.law_except_domain
#assert_axioms Spec.Model.law_except_at Spec.Model.law_except_other Spec.Model.law_except_path
#assert_axioms Spec.Model.law_extend Spec.Model.law_tuple Spec.Model.law_divmod Spec.Model.law_prime
#assert_axioms Spec.Model.law_prime_twice Spec.Model.law_prime_op Spec.Model.law_unchanged Spec.Model.law_box
#assert_axioms Spec.Model.law_angle Spec.Model.law_box_angle Spec.Model.law_enabled Spec.Model.law_step_enabled
#assert_axioms Spec.Model.law_let_op Spec.Model.law_permutations Spec.Model.law_inst_op Spec.Model.law_inst_subst
#assert_axioms Spec.Model.law_tstep Spec.Model.law_texists Spec.Model.law_tforall Spec.Model.law_tbox
#assert_axioms Spec.Model.law_tdiamond Spec.Model.law_tbox_now Spec.Model.law_tbox_box Spec.Model.law_tleadsto
#assert_axioms Spec.Model.law_tleadsto_refl Spec.Model.law_twf Spec.Model.law_tsf Spec.Model.law_tsf_wf
#assert_axioms Spec.Model.law_tCase_agree Spec.Model.law_tCase_one

-- The rule of invariance (INV1), for proofs of `Spec => []Safe`
#assert_axioms Spec.Model.inv_rule Spec.Model.inv_rule_den Spec.Model.den_state Spec.Model.stateOkR?_sound Spec.Model.imp_box_sub Spec.Model.inv_cite Spec.Model.box_of_inv
#assert_axioms Spec.Model.den_frame Spec.Model.prime_frame Spec.Model.prim_frame Spec.Model.twin_reads Spec.Model.preludeScope_frame
#assert_axioms Spec.Model.preludeScope_state Spec.Model.modSem_flat
#assert_axioms Spec.Model.spec_of_steps Spec.Model.constScope_eq Spec.Model.statePred_of_check
#assert_axioms Spec.Model.update_apply Spec.Model.update_mem_FuncSet Spec.Model.holds_mem_intvl'
#assert_axioms Spec.Model.fcn_eq_iff Spec.Model.fapply_ite
#assert_axioms Spec.Model.record_apply Spec.Model.record_eq_iff Spec.Model.record_eq_false Spec.Model.record_ne_length
#assert_axioms Spec.Model.holds_mem_recordSet Spec.Model.den_record Spec.Model.den_recordSet
#assert_axioms Spec.Model.wf1_rule Spec.Model.wf1_den
#assert_axioms Spec.Model.sf_wf Spec.Model.progress_rule Spec.Model.fair_wf Spec.Model.fair_sf
#assert_axioms Spec.Model.progress_den Spec.Model.den_prim1 Spec.Model.den_prim2
#assert_axioms Spec.Model.wf_sat Spec.Model.sf_sat Spec.Model.leadsTo_sat Spec.Model.box_sat Spec.Model.atom_sat
-- (`Manyanlib/Ref/Spec/ToLtl.lean`: `toLtl` writes the formulas the prover states)
#assert_axioms Spec.Model.writes_atom Spec.Model.writes_box Spec.Model.writes_leadsTo Spec.Model.writes_wf
  Spec.Model.writes_sf Spec.Model.writes_and Spec.Model.writes_imp Spec.Model.writes_name Spec.Model.sat_of_writes
  Spec.Model.writes_wf_den Spec.Model.writes_sf_den Spec.Model.constBool_action Spec.Model.atomIn_reads
#assert_axioms temporal_calm temporal_hot calmWorld_of
#assert_axioms temporal_calm_values temporal_all Spec.Model.writes_all Spec.Model.forall_set
#assert_axioms Spec.Model.scopeOf_timeless Spec.Model.den_set_of_ev
#assert_axioms Spec.Model.holds_den_all Spec.Model.closeE_mp Spec.Model.closeE_imp_self
#assert_axioms Spec.Model.holds_den_ex Spec.Model.closeE_pick
#assert_axioms Spec.Model.progress_all Spec.Model.wf1_all Spec.Model.sf1_all Spec.Model.statePred_cons_of_check
#assert_axioms Spec.Model.closeE_lift2 Spec.Model.closeE_witness Spec.Model.closeE_witness_any
#assert_axioms Spec.Model.WF_suffix Spec.Model.SF_suffix Spec.Model.fair_sf_from Spec.Model.ev_sat
#assert_axioms Spec.Model.den_elem Spec.Model.mem_const
#assert_axioms Spec.Model.den_lit Spec.Model.mem_lit Spec.Model.writes_eventually
  Spec.Model.constsScope_state Spec.Model.constsScope_none Spec.Model.statePred_of_scope
  Spec.Model.statePred_cons_of_scope Spec.Model.constsScope_const Spec.Model.constsScope_op
#assert_axioms Spec.Model.refine_rule Spec.Model.refine_den
#assert_axioms flattenParts_unchecked flattenParts_unchecked' Spec.Model.modSem_flatOk Spec.Model.valScope_constsScope
#assert_axioms Spec.Model.flatOk?_avoids Spec.Model.eq_ok_of_isOk
#assert_axioms Spec.Model.not_eq_FALSE Spec.Model.conj_eq_FALSE Spec.Model.disj_eq_FALSE Spec.Model.imp_eq_FALSE
#assert_axioms Spec.Model.eq_eq_FALSE
-- `UNION` of any set expression, and a set operator where a value is needed (a tuple's element, a record's field,
-- a function's value), where ref's value keeps no set unevaluated (`Manyanlib/Ref/Spec/SetVal.lean`).
#assert_axioms Spec.Model.union_setE_rep Spec.Model.tuple_setVal_rep Spec.Model.record_setVal_rep
  Spec.Model.binder_fcn_setVal_rep Spec.Model.mkFcn_setVal_rep
-- `F -+-> G` of any `F`, constraints too: where `ref model` says `G` holds (`While.propertyHolds`), every
-- behavior of the specification, fair, in every model satisfies it, `F` read as `tsem` reads it where it is
-- not of the fragment too; `While.solve` answers so where `While.check` has no answer.
#assert_axioms While.propertyHolds_true Spec.Model.property_tsem_model Spec.Model.model_whilePlus_of_property
#assert_axioms Spec.Model.scopeOf_post Spec.Model.scopeOf_withOp
-- A function ref keeps unevaluated, `[x \in S |-> e]` over a set not enumerated, stands for the function in every model, applied,
-- under `DOMAIN`, `EXCEPT`ed and `=` (`Manyanlib/Ref/Spec/FcnLazy.lean`).
#assert_axioms Spec.Model.fcn_lazyRep Spec.Model.fcn_eval_rep Spec.Model.LazyFcnRep.app Spec.Model.FcnValRep.app
#assert_axioms Spec.Model.strict1_domain_fcnValRep Spec.Model.update_lazyFcn
#assert_axioms Spec.Model.equal_lazyFcn Spec.Model.eq_fcnValRep Spec.Model.strict2_eq_fcnValRep Spec.Model.strict2_neq_fcnValRep
-- An instance of a module with LOCAL definitions, `PlainL`, is as its proof takes it.
#assert_axioms Spec.Model.FlatAt.ofPlainL Spec.Model.FlatOf.plainL
-- An instance reads its module as written where the module's twin differs only in writing `WF_v(A)` as `[](...)`,
-- which `den` reads as `default`, as `[]` and every temporal operator (`Manyanlib/Ref/Spec/TwinDen.lean`).
#assert_axioms Spec.Model.den_tw Spec.Model.scopeOf_tw Spec.Model.definedSeq_tw Spec.Model.FlatAt.ofPlainK
  Spec.Model.FlatOf.plainK Spec.Model.FlatOf.plainTw Spec.Model.twinReads?_flatOf
-- An operator whose body does not prime (`Spec.pw?`), and applies only operators that do not, reads each argument only at
-- the moment it is applied at: arguments that mean the same there give the same value, where the scope it is in does
-- not change them (`Manyanlib/Ref/Spec/Pointwise.lean`). The checker's `kdecide` is `PwScope.op`, each such operator's
-- fact `PwScope.agree`, and, of one that reads no variable, of any moment, `PwScope.val`.
#assert_axioms Spec.plainMeaning_pointwise Spec.Model.den_pointwise
#assert_axioms Spec.PwScope.nil Spec.PwScope.op Spec.PwScope.agree Spec.PwScope.val
-- A recursive set `R(n) == {y \in S : p}` that only grows (`p` uses `R` only under `/\`, `\/`, `\E` and `\in`)
-- has a fixed point in every model, so `Den.knotFn` takes one (`Mono.exists`, `opOf_fix`, `scopeRec_fix`); what
-- `ref` finds true of an assumption by expanding `R` finitely often holds of every fixed point
-- (`Pos.mono`, `Pos.unfold`, `mono_assume`, `model_assume_holds_unfold`; `Manyanlib/Ref/Spec/Monotone.lean`, `MonoAssume.lean`).
#assert_axioms Spec.Model.Mono.exists Spec.Model.Pos.mono Spec.Model.Pos.unfold Spec.Model.mono_assume
  Spec.Model.scopeRec_fix Spec.Model.opOf_fix Spec.Model.model_assume_holds_unfold
-- Whichever fixed point `R` is, it lies in the finite expansions of its upper bound (`Q(y) == y \in S`, each
-- level `y \in S /\ p` with `Q` read for `R`: `Pos.fold`, `chain_foldU`), so an assumption that uses `R` only
-- as `t \notin R(a)` holds in every model where `ref` finds its expansion TRUE (`Neg.fold`, `mono_assume_neg`,
-- `model_assume_holds_unfoldN`; `Manyanlib/Ref/Spec/MonoNeg.lean`).
#assert_axioms Spec.Model.Pos.fold Spec.Model.Neg.fold Spec.Model.mono_assume_neg Spec.Model.model_assume_holds_unfoldN
-- An assumption that denies a claim of a recursive set that only grows is FALSE where the claim's expansion is TRUE
-- (`model_assume_fails_unfold`; `Manyanlib/Ref/Spec/MonoAssume.lean`).
#assert_axioms Spec.Model.mono_assume_fails Spec.Model.model_assume_fails_unfold


-- A module that extends one with an instance of a module of its own, as written: read with that module in its place.
#assert_axioms Spec.Model.defined_splicesWritten Spec.Model.writtenFlat?_at Spec.Model.writtenFlat?_defs Spec.Model.written_ops_in

#assert_axioms Spec.Model.law_cdot Spec.Model.law_enabled_cdot

-- `\EE` and `\AA` as `tden` reads them (`Manyanlib/Ref/Spec/Temporal.lean`, `Manyanlib/Ref/Open.lean`): *The Temporal
-- Logic of Actions* §8.2's formula (49), `\AA h : F` as `~\EE h : ~F`; of a behavior of `vars`, `\EE` is `Hidden`.
#assert_axioms Spec.Model.law_tEE Spec.Model.law_tEE_hidden Spec.Model.law_tEE_intro Spec.Model.law_tEE_mono
#assert_axioms Spec.Model.law_tAA Spec.Model.law_tAA_elim Spec.Model.law_tAA_mono Spec.Model.law_tAA_EE
-- An instance's `ENABLED` inside a larger atom is read through its twin, as a whole atom's is (#289).
#assert_axioms Spec.Model.law_atom_not Spec.Model.law_atom_and Spec.Model.law_atom_or Spec.Model.law_atom_imp
#assert_axioms Spec.Model.law_atom_iff Spec.Model.law_tnot

-- `F -+-> G` as `tden` reads it (`Manyanlib/Ref/Spec/Temporal.lean`): *Specifying Systems* §16.2.4, as `WhilePlus` (`Manyanlib/Ref/Open.lean`)
-- has it but for the extension of a prefix being of `vars`; of a behavior of `vars` the two are one, where `F` and `G` read no other name.
#assert_axioms Spec.Model.law_tWhile_def Spec.Model.law_tWhile
-- Of `tden`, where `While.check` says `F -+-> G` holds, it holds of every behavior of the specification in every model; where
-- violated, a fair behavior does not satisfy it; of a property, it holds (`Manyanlib/Ref/Spec/OpenRun.lean`).
#assert_axioms Spec.Model.whileBy_holds_model Spec.Model.whileBy_violated_model Spec.Model.tdenWhile_iff Spec.Model.tscopeOf_while
#assert_axioms Spec.Model.tWhile_holds_model Spec.Model.tWhile_violated_model
#assert_axioms Spec.Model.model_tWhile_holds Spec.Model.model_tWhile_violated Spec.Model.model_tWhile_of_property


-- A `CASE` of guards that change from moment to moment, in a temporal formula (`Manyanlib/Ref/Check.lean`,
-- `toLtl`'s `settled`): read only where its guards leave no value open at any step the search reaches (`settledF`:
-- the first true guard has each later true one say the same arm, or none is true and there is an `OTHER`),
-- as `tden` reads it (`caseSat`, which `caseSat_first` takes where they leave none open).
#assert_axioms Spec.Model.caseSat_first caseFormula_sat settledF_sat settledF_all
#assert_axioms Spec.Model.settledE_caseSettled toLtl_mono Model.unsat_run Graph.settledAt_sound
#assert_axioms Spec.Model.model_property_holds_model Spec.Model.CalmIn.never
-- A function, a tuple, a record whose values are set expressions, applied: ref's value, kept unevaluated or not.
#assert_axioms Spec.Model.map_app_setRep Spec.Model.app_keyed_setRep Spec.Model.mkFcn_nodup Spec.Model.record_fapply
-- The rows of a configuration, but those of an operator it substitutes, are leading definitions: none are left for `mkWorld`.
#assert_axioms Spec.Model.rowsAsDefs_rows
-- A row that names a model value reads it as the constant `$row!a`; and the module as written, with the operator constants
-- of the configuration, is a `ValScope` of them (so a module with an INSTANCE is proved as written: no `hio`).
#assert_axioms Spec.Model.valScope_writtenScope

-- Functions over `Nat` that apply each other (`fact1[n] == fact[n]`, `fact[n] == ... fact1[n - 1]`): no finite expansion
-- fixes a whole function, but every model has one solution of the run, by recursion on `(n, position)`, and any two are
-- one, so `knotFn` means it (`Manyanlib/Ref/Spec/Recursive.lean`).
#assert_axioms Spec.Model.mutualNat_exists Spec.Model.mutualNat_unique Spec.Model.knot_unique Spec.Model.knotFn_solves

-- A definition `f == [x \in S |-> e]` ref keeps unevaluated, named where a function goes: applied (`Core.appFcn`), under
-- `DOMAIN` (`SetE.domFcn`), `EXCEPT`ed (`FcnE.except`) and compared (`Core.eqFcn`): the function stands for
-- itself in every model, written out or kept unevaluated (`Manyanlib/Ref/Spec/Correct.lean`, `FcnLazy.lean`).
#assert_axioms Spec.Model.fcnE_rep Spec.Model.ev_fcn_sound Spec.Model.update_fcnValRep Spec.Model.FcnValRep.canon

-- A function `[x \in S |-> e]` written where a function goes (`FcnE.lit`: `[[x \in Nat |-> x] EXCEPT ![2] = 7][3]`), a `LET` of
-- one (`Core.letFcn`, `EnvRep.fcnLit`: `LET f == [x \in Nat |-> x] IN f[3]`; `ev_sound` and `fcnE_rep` above cover both), and
-- `DOMAIN [x \in Nat |-> e]`, which means `Nat` whatever `e` is: ref keeps the set, no value written out says so.
#assert_axioms Spec.Model.model_domain_same

-- A whole tuple or record of set expressions as a value, compared (`Core.eqPart`): ref writes the function out and keeps a member
-- unevaluated where its set is, `PartRep` (`Manyanlib/Ref/Spec/PartRep.lean`); where nothing is, it is `Rep`.
#assert_axioms Spec.Model.PartRep.eq Spec.Model.PartRep.canon Spec.Model.PartRep.tuple Spec.Model.partRep_iff_rep
#assert_axioms Spec.Model.partE_rep Spec.Model.ev_part_sound
-- `[f EXCEPT ![k] = e]` of one of them (`PartE.except`), `e` a set expression that does not name `@` (`plain`), and its
-- value at a key (`SetE.exceptApp`): ref writes the function out, its value at `k` replaced by a set (`update_partRep`),
-- and no `@` is bound, as `den_plain` says the meaning of `e` does not read it (`Manyanlib/Ref/Spec/PartUpdate.lean`).
#assert_axioms Spec.Model.update_partRep Spec.Model.plain_ev_gen Spec.Model.plain_ev Spec.Model.den_plain Spec.Model.setlit_ev
-- `[f EXCEPT ![k] = @]` (`PartE.exceptAt`, `SetE.exceptAtApp`, and `lazyE?`'s `EXCEPT`): the old component stands for itself, so no `@` is bound to a non-`Rep`.
#assert_axioms Spec.Model.eq_at

-- A whole function `[x \in S |-> e]` with `e` a set expression, `S` of `Core` (`PartE.fcn`): `mkFcn_part`, in `partE_rep`.
-- `\in` of a tuple, record or function of set expressions in `{p1, ..., pn}` of them (`Core.memPart`): the set's members
-- stand for the members of a set of functions (`PartsRep`), and `\in` of one is as `=` says (`PartRep.eq`).
#assert_axioms Spec.Model.mkFcn_part Spec.Model.mkSet_partsRep Spec.Model.PartsRep.canon Spec.Model.PartsRep.mem
#assert_axioms Spec.Model.const_den_part

-- A whole function `[x \in S |-> e]` of set expressions, `S` a set ref keeps unevaluated (`Nat`, `SUBSET T`), compared
-- (`PartL.fcn`): ref keeps it unevaluated; `=` finds it apart from a function written out, whose domain is finite
-- (`Manyanlib/Ref/Spec/PartLazy.lean`); of two such functions it answers nothing but `e = e`.
#assert_axioms Spec.Model.equal_lazyFcn Spec.Model.LazyPartRep.ne_part Spec.Model.PartValRep.eq Spec.Model.PartValRep.canon
#assert_axioms Spec.Model.part_fcn_rep Spec.Model.partL_rep Spec.Model.ev_part_sound
#assert_axioms Spec.Model.const_den_partL

-- `\in` of a tuple, a record or a function of set expressions in a `\cup` of sets `{p1, ..., pn}` of them (`PartSetE.cup`):
-- ref enumerates the union, and its members stand for those of the set of functions (`partSet_rep`, `PartsRep`).
#assert_axioms Spec.Model.partSet_rep Spec.Model.const_den_partSet

-- `\in` of a function ref has written out, whose values may be kept unevaluated (`PartRep`), or of a value standing for a set
-- (`SetRep`), in a set ref keeps unevaluated (`Manyanlib/Ref/Spec/PartMem.lean`): `SUBSET`, `[A -> B]`, `Nat`, `Int`, `\cup`,
-- `\cap`, `\`. Where the probe is ground it is `MemRep`'s (`PartMemRep.memRep`, `SetMemRep.memRep`).
#assert_axioms Spec.Model.PartMemRep.memRep Spec.Model.SetMemRep.memRep Spec.Model.PartMemRep.rep
#assert_axioms Spec.Model.ProbeMem.cup Spec.Model.ProbeMem.diff Spec.Model.ProbeMem.cap
#assert_axioms Spec.Model.PartMemRep.cup Spec.Model.PartMemRep.cap Spec.Model.PartMemRep.diff
#assert_axioms Spec.Model.SetMemRep.cup Spec.Model.SetMemRep.cap Spec.Model.SetMemRep.diff
#assert_axioms Spec.Model.PartMemRep.nat Spec.Model.PartMemRep.int Spec.Model.PartMemRep.subset Spec.Model.PartMemRep.funSet
#assert_axioms Spec.Model.SetMemRep.nat Spec.Model.SetMemRep.int Spec.Model.SetMemRep.of_rep Spec.Model.SetMemRep.of_memRep
#assert_axioms Spec.Model.PartMemRep.of_parts Spec.Model.funSet_partRep Spec.Model.subset_setMemRep Spec.Model.PartRep.app

-- `\in` of a tuple, a record or a function of set expressions in `[A -> B]` or `Seq(B)` (`PartFunE`), in a
-- `\cap` or `\` of sets `{p1, ..., pn}` of them (`PartSetE.cap`, `PartSetE.minus`), and in a `\cap` or `\` of one with
-- a `PartFunE` set (`PartMemE.capFun`, `PartMemE.minusFun`).
#assert_axioms Spec.Model.mkSet_filter_partsRep Spec.Model.partMem_fun Spec.Model.partMem_seq Spec.Model.PartMemRep.seq Spec.Model.seq_partRep
  Spec.Model.partFun_rep Spec.Model.partMem_rep Spec.Model.const_den_partFun Spec.Model.const_den_partMem

-- A finite set written out where a value is needed: one `Rep` lemma per operator (`\cup`, `\cap`, `\`, `SUBSET`,
-- `[A -> B]`, `\X`, a record set), and the value of a set expression, a tuple, record or function of set expressions,
-- where ref's value is written out (`Manyanlib/Ref/Spec/SetValue.lean`).
#assert_axioms Spec.Model.cup_valRep Spec.Model.cap_valRep Spec.Model.setminus_valRep Spec.Model.subset_valRep
  Spec.Model.funSet_valRep Spec.Model.product_valRep Spec.Model.recordSet_valRep
#assert_axioms Spec.Model.fragment_set_rep Spec.Model.fragment_part_rep Spec.Model.partE?_sound'
-- What `ref` gives such an expression read on standard input.
#assert_axioms Spec.Model.model_setvalue Spec.Model.model_partvalue
-- `=` of two sets of sets, a member kept unevaluated (`Core.eqSets`): `\in` of a member in the other, and `=` of the two,
-- answer as every model has it (`SetsRep.mem`, `SetsRep.eq`, `setsRep_eq`), and ref's value of `{S1, ..., Sn}` (`sets_lit_rep`).
#assert_axioms Spec.Model.SetsRep.mem Spec.Model.SetsRep.eq Spec.Model.setsRep_eq Spec.Model.sets_lit_rep Spec.Model.const_den_sets
-- A set of set expressions, `{{1, 2} \X {3}}`, written out.
#assert_axioms Spec.Model.SetsRep.rep_of_ground Spec.Model.sets_rep Spec.Model.setsE?_sound Spec.Model.model_setsvalue
-- The arguments of a call that are set expressions, and the operators of a `LET` whose bodies are.
#assert_axioms Spec.Model.argsKind?_get Spec.Model.OpBody.mk Spec.Model.EnvRep.callBound Spec.Model.EnvRep.zipCall


-- A temporal operator reached through an operator the module defines (its arguments expressions that stay so) or a `LET`
-- operator (`Manyanlib/Ref/Spec/TemporalRun.lean`): `toLtl` wraps the closures an atom names around it as `LET`s (`wrapEnv`,
-- `Check.lean`), which mean what the environment binds (`wrapEnv_den`); the formula it writes holds where `tden` says the
-- formula does (`toLtl_tden_cl`), so `toLtl_tsem` covers it.
#assert_axioms Spec.Model.wrapEnv_den Spec.Model.leafAtom_cl Spec.Model.toLtl_tden_cl Spec.Model.den_wraps
#assert_axioms Spec.Model.ClEnv.params Spec.Model.mentions_namesIn Spec.Model.stay_args_plain
#assert_axioms leafAtom_vals leafAtom_nil
-- A closure may name its own name where `wrapEnv` wraps it (`safeOrder`: no `LET` captures a name of an earlier one), so an
-- operator applied to an argument that calls an operator on it is read through nested closures.
#assert_axioms Spec.Model.safeOrder_pairwise

-- A quantifier over all values that TLC refuses, `\E x : x = e /\ P`, `\A x : x = e => P`, `\E x : x = e`,
-- `CHOOSE x : x = e`, `\E x : x \in S /\ P` and `\A x : x \in S => P`, written as the bounded form or the
-- value it is, and `e = e`, `e # e`, `e \/ TRUE`, `e /\ FALSE` and `e => TRUE` of an `e` with a quantifier over all
-- values, or that names a definition with one, as `TRUE`, `FALSE`, `TRUE`, `FALSE` and `TRUE`, and a `LET` of such a
-- definition that is not used as its body, `IF FALSE THEN e ELSE b` and `IF TRUE THEN a ELSE e` of such an `e` as `b` and `a`,
-- and `\A x \in {} : e` and `\E x \in {} : e` of such an `e` as `TRUE` and `FALSE`, and such an `e` as an argument of a
-- call of an operator that reads none of its arguments there as `TRUE` (`Expr.onePoint`), means the same in every model of
-- TLAPS's axioms, under any scope that binds none of `=`, `#`, `/\`, `\/`, `=>`, `\in`, `{}` and `IF`, and binds each
-- operator the call names, `Ig`, to one that reads none of its arguments at the positions given (`IgnScope`), where no
-- name the expression binds is one of those (`Manyanlib/Ref/Spec/OnePoint.lean`). The scope of a flat module's definitions
-- is such a scope for the operators `Module.ignoring` gives (`ignScope_scopeRec`).
#assert_axioms Spec.Model.den_onePoint Spec.Model.den_rewriteForms Spec.Model.ignScope_scopeRec
-- an expression on standard input with those forms, which `manyan-sem` evaluates written as their bounded form or value, is
-- the value it finds in every model (`model_value`, `model_same`)
#assert_axioms Spec.Model.model_value_forms Spec.Model.model_same_forms

end Manyanlib.Ref
