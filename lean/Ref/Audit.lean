import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Ref.Check
import Ref.Sound
import Ref.Choice
import Ref.Canon
import Ref.Lazy
import Ref.Mono
import Ref.Ext
import Ref.Twin
import Ref.Fragment
import Ref.Behavior
import Ref.GenComplete
import Ref.Tableau
import Ref.Graph
import Ref.Seqs
import Ref.Sets
import Ref.Fcns
import Ref.Enabled
import Ref.Ints
import Ref.Validate
import Ref.Spec.Models
import Ref.Spec.Den
import Ref.Spec.Sets
import Ref.Spec.Rep
import Ref.Spec.Peano
import Ref.Spec.Arith
import Ref.Spec.Tuples
import Ref.Spec.Equal
import Ref.Spec.Correct
import Ref.Spec.Module
import Ref.Spec.Verdict
import Ref.Spec.Complete
import Ref.Spec.Decide
import Ref.Modules
import Ref.Temporal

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

namespace Ref

-- The definition: answers agree across oracles and depths (`Ref/Sound.lean`, `Ref/Mono.lean`).
#assert_axioms sem_agree sem_mono
-- An answer at a next state enumeration has unfinished is the answer once it is whole (`Ref/Ext.lean`).
#assert_axioms sem_ext
-- Enumeration gives exactly the states an action or initial predicate allows (`Ref/GenComplete.lean`).
#assert_axioms states_complete genStates_complete Model.steps_iff Model.initStates_iff Model.moves_iff
-- `=` and `CHOOSE` on values written differently (`Ref/Choice.lean`, `Ref/Canon.lean`).
#assert_axioms eqSound_tie choose_eq computed_eq canon_feq plain_inj
-- `=` of sets of different sizes, whatever TLA⁺ leaves open of their members.
#assert_axioms Ctx.equal_sound pigeon Fits.functional
-- The search finds each reachable state at its least depth (`Ref/Behavior.lean`).
#assert_axioms Sys.behaves_iff explore_sound explore_least explore_complete exploreFast_eq
#assert_axioms firstBad_some firstBad_none searched_inj Model.explore_eq
-- So does a search cut short, of the levels it has.
#assert_axioms exploreTo_sound exploreTo_complete exploreTo_least exploreToFast_eq
-- Traces and lassos, and temporal formulas on them.
#assert_axioms accepts_behaves lasso_behaves holdsOnLasso_iff wf_iff sf_iff
-- A violation `ref model` reports is shown by a fair behavior (`Ref/Check.lean`).
#assert_axioms Model.validate_sound
-- The tableau's steps: a behavior satisfying a formula meets one of its ways, step after step (`Ref/Tableau.lean`).
#assert_axioms number_spec expand_complete tableau_first tableau_next
-- Where the search of the tableau's product finds no fair cycle, and what it built checks, no behavior satisfies the formula.
#assert_axioms tableau_none satisfiable_none
-- A run of the system the search explores is a path of the graph of its levels (`Ref/Graph.lean`).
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
-- A property reported to hold has no fair violating run.
#assert_axioms Model.check_prop Model.check_property Model.check_holds
-- A property reported violated: a state or step TLC checks as it finds it violates it, or a lasso `validate`
-- accepts.
#assert_axioms boxViolates_true Model.violatedIn_true Model.check_violated
-- Sets kept unevaluated and their twins (`Ref/Lazy.lean`, `Ref/Twin.lean`, `Ref/Fragment.lean`).
#assert_axioms sameMembers_of_eq mem_agree equal_twin apply_twin choose_twins
#assert_axioms Frag.mono Fits.eq_good Frag.good Frag.twins
-- Sequences as the Sequences module defines them, by domain and application (`Ref/Seqs.lean`).
#assert_axioms app_tuple seq?_tuple len_tuple domain_tuple head_tuple tail_tuple append_tuple concat_tuple subseq_tuple
-- Sets as TLA⁺ defines them, where `=` is `Val.feq` (`Ref/Sets.lean`).
#assert_axioms Ctx.mkSet_sound Ctx.cup_mem Ctx.cap_mem Ctx.diff_mem Ctx.card_mkSet Ctx.card_cup_single Ctx.subseteq_iff Ctx.subset_mem Ctx.union_mem
-- Functions and ENABLED as TLA⁺ defines them (`Ref/Fcns.lean`, `Ref/Enabled.lean`).
#assert_axioms Ctx.mkFcn_sound fcn_app fcn_app_elem except_domain except_app enabled_sem
-- Integers as the Integers module defines them (`Ref/Ints.lean`).
#assert_axioms divmod arith_int pow_int range_mem
-- A part of a temporal formula of constant level, which `toLtl` folds, is the same in every state (`Ref/Const.lean`).
#assert_axioms tie_const
-- The formula `toLtl` writes of a temporal formula holds of a behavior just where the formula means it does, `[]`, `<>`, `~>`, `WF` and `SF` as Specifying Systems defines them (`Ref/Temporal.lean`).
#assert_axioms toLtl_sat wf_logic sf_logic Model.check_holds_tsat Model.check_holds_spec Model.validate_violates
-- The built-ins' denotations are those of the standard modules' own definitions (`Ref/Modules.lean`).
#assert_axioms len_def head_def tail_def append_def concat_def seq_def range_def div_def mod_def order_defs neg_def cardinality_def card_recurs isFiniteSet_def
-- -validateTrace's search finds as many of a trace's states as some behavior has (`Ref/Validate.lean`).
#assert_axioms levels_ne traceNext_out traceNext_in reach_follows trace_inj follows_found Model.followed_iff Model.reachedNext_iff

-- The trusted core, TLAPS's object logic (`Ref/Spec/Logic.lean`): its connectives, quantifiers and `{}` as Isabelle/TLA+ proves them (`Ref/Spec/Facts.lean`).
#assert_axioms Spec.Model.holds_eq Spec.Model.holds_not Spec.Model.holds_conj Spec.Model.holds_Ex Spec.Model.holds_All Spec.Model.emptysetEmpty
-- It has a model, of sets built in Lean (`Ref/Spec/ZF.lean`, `Ref/Spec/Models.lean`): its axioms are consistent.
#assert_axioms Spec.consistent
-- Pairs, `\cup` and enumerated sets in every model (`Ref/Spec/Sets.lean`).
#assert_axioms Spec.Model.ext Spec.Model.holds_mem_upair Spec.Model.holds_mem_union Spec.Model.holds_mem_enum Spec.Model.enum_eq_iff
-- What ref finds equal is equal in every model (`Ref/Spec/Rep.lean`).
#assert_axioms Spec.Model.feq_sound
-- What Integers.thy chooses satisfies the extended Peano axioms in every model (`Ref/Spec/Peano.lean`).
#assert_axioms Spec.Model.peano
-- Distinct integers are distinct, and `+`, `-`, `*`, `<=`, `\\div`, `%` of numerals are Lean's, in every model
-- (`Ref/Spec/Peano.lean`, `Ref/Spec/Arith.lean`).
#assert_axioms Spec.Model.ofInt_inj Spec.Model.primrec_ofInt Spec.Model.addint_ofInt Spec.Model.subint_ofInt Spec.Model.multint_ofInt Spec.Model.leq_ofInt Spec.Model.div_ofInt Spec.Model.mod_ofInt
-- `<<a1, ..., an>>` is the function on 1..n to its elements; different tuples and strings differ (`Ref/Spec/Tuples.lean`).
#assert_axioms Spec.Model.tuple_eq Spec.Model.Len_seqOf Spec.Model.tuple_inj Spec.Model.str_inj
-- Where ref's `=` and `\in` an enumerated set answer, every model agrees (`Ref/Spec/Equal.lean`).
#assert_axioms Spec.Model.eq_sound Spec.Model.mem_sound
-- Where ref's evaluator gives a value of an expression of the fragment `Core`, every model agrees (`Ref/Spec/Correct.lean`).
#assert_axioms Spec.Model.canon_sound Spec.Model.ev_sound Spec.Model.sem_sound
#assert_axioms Spec.Model.recfcn_rep Spec.Model.recfcn_app Spec.Model.app_agree Spec.Model.isFinite_rep
#assert_axioms Spec.Model.selectOf_seq Spec.Model.select_rep Spec.Model.preludeScope_select
#assert_axioms Spec.Model.natRec_fix Spec.Model.den_pred Spec.Model.natRec_rep Spec.Model.natRec_eval
-- Of a set expression (`SetE`: `Nat`, `Int`, `SUBSET`, `Seq`, `[A -> B]`, `\X`, record sets, `\cup`, `\cap`, `\`), what ref gives,
-- enumerated or kept unevaluated, stands for the set (`Ref/Spec/Lazy.lean`, `Ref/Spec/Correct.lean`).
#assert_axioms Spec.Model.memRep_filter Spec.Model.ev_set_sound Spec.Model.subseteq_memRep Spec.Model.cup_setRep Spec.Model.cap_setRep Spec.Model.setminus_setRep Spec.Model.subset_setRep Spec.Model.seq_setRep Spec.Model.funSet_setRep Spec.Model.product_setRep Spec.Model.recordSet_setRep
-- `Cardinality` of n distinct elements is n, as FiniteSets defines it by a recursive function, and `a ^ b` the power
-- `CHOOSE`n; ref's of an enumerated set is (`Ref/Spec/Card.lean`, `Ref/Spec/Lazy.lean`).
#assert_axioms Spec.Model.card_enum Spec.Model.card_rep Spec.Model.powOf_ofInt Spec.Model.powOf_ofInt_neg Spec.Model.pow_rep
-- A set ref keeps unevaluated and marks infinite is infinite in every model, so not `IsFiniteSet`; `Cardinality` and
-- `IsFiniteSet` of a set expression are as ref has them (`Ref/Spec/Lazy.lean`, `Ref/Spec/Correct.lean`).
#assert_axioms Spec.Model.not_isFinite Spec.Model.infinite_of_manyProduct Spec.Model.infinite_setminus Spec.Model.infinite_Seq Spec.Model.infinite_String Spec.Model.preSet_rep Spec.Model.SetE.denArgs
-- `den` reads of its scope only the names an expression mentions (`Ref/Spec/Module.lean`).
#assert_axioms Spec.Model.den_agree
-- What ref gives an expression of the fragment in a module whose definitions mention only those
-- before them, and an operator itself, every model gives it, as `sem` means it in the module
-- (`Ref/Spec/Module.lean`), where each operator has one that satisfies its definition (`Solvable`;
-- so has each that does not apply itself: `solvable`).
#assert_axioms Spec.Model.module_sound Spec.Model.mkWorld_substs Spec.Model.solvable
-- An invariant `ref model` reports violated, of a module and specification of the fragment, the invariant of it
-- or `ENABLED` of it (`InvE`), is false at a state a run of the specification reaches, in every model where the
-- constants and the run's states are as ref has them, and, of `ENABLED`, that tells apart the values ref tells
-- apart (`Ref/Spec/Complete.lean`).
#assert_axioms Spec.Model.ModOk.lookup_def Spec.Model.invariant_den
#assert_axioms Spec.Model.invariant_violated
-- An invariant `ref model` reports not violated holds at every state of every behavior of the specification, in
-- every model where the constants are as ref has them: each state a model allows, ref enumerates, of ref's values
-- (`Ref/Spec/Complete.lean`; `Model.check_invariant_holds`, of ref's search, in `Ref/Graph.lean`).
#assert_axioms Model.check_invariant_holds Spec.Model.states_M Spec.Model.genStates_M Spec.Model.invariant_holds
-- A deadlock `ref model` reports is a state a run reaches from which no model allows a step; where it reports
-- none, every model allows a step from each state of each behavior (`Ref/Spec/Complete.lean`).
#assert_axioms Model.explore_reachable Model.check_no_deadlock Spec.Model.run_sound Spec.Model.behavior_reached
#assert_axioms Spec.Model.deadlock_reached Spec.Model.deadlock_free
-- `ENABLED A` where ref answers it without a universe is TLAPS's
#assert_axioms Spec.Model.enabled_iff
-- `ENABLED A` an instance marks, where ref answers it so, is Specifying Systems' `I!(ENABLED A)` (`atomIn`)
#assert_axioms Spec.Model.enabledAt_marked
-- Each behavior a model allows is a run of ref's search, and a property ref reports holds holds of it
-- (`Ref/Spec/Complete.lean`).
#assert_axioms Spec.Model.reached Spec.Model.behavior_run Spec.Model.property_holds Spec.Model.property_holds_model
#assert_axioms Spec.Model.atom_holds Spec.Model.propAtom_holds Spec.Model.property_violated_model
-- Checkers of the fragment answer true only of its expressions (`Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.atomOk?_sound Spec.Model.propAtomOk?_sound Spec.Model.invOk?_sound Spec.Model.core?_sound Spec.Model.setE?_sound Spec.Model.predOnly?_sound Spec.Model.natRecOk?_sound
#assert_axioms Spec.Model.mentions?_complete Spec.Model.laterOk?_sound Spec.Model.modOk?_sound Spec.Model.specOk?_sound
-- An invariant `ref model` reports violated, of a configuration giving constants values, where the checkers find
-- the module and what it checks of the fragment, is false at a state a run of the specification reaches
-- (`Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.mkModel_ctx Spec.Model.constsOf_eq Spec.Model.reorder_lookup Spec.Model.DefsRep.congr Spec.Model.model_invariant_violated
-- An invariant `ref model` reports not violated, of such a configuration, holds at every state
-- of every behavior of the specification (`Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.model_world Spec.Model.model_invariant_holds
-- The same of deadlock, the next-state action of the fragment too (`Ref/Spec/Decide.lean`).
#assert_axioms Spec.Model.nextOk?_sound Spec.Model.model_deadlock_reached Spec.Model.model_deadlock_free
#assert_axioms Spec.Model.model_property_holds Spec.Model.model_property_holds_model
#assert_axioms Spec.Model.model_property_violated_model
-- What `ref proof` reports proved meets those premises; a verdict of a search cut short is covered too.
#assert_axioms Spec.Model.fragmentOf?_sound Model.reports_invariant Model.reports_deadlock

end Ref
