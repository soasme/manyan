
/-! Each premise of `<Thm>_spec` holds, its two sides as the theorem has
them, of one world: `Procs = {1, 2}`, `N = 2`, evaluating 12 deep. -/
namespace FairInlineBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- premises
-- world v0 = (.set [.int 1, .int 2])
-- world v1 = (.int 2)
-- world vs_CupAt1 = [.int 0, .int 1, .int 2]
-- world vs_CrossAt1 = [.fcn [(.int 1, .int 1), (.int 2, .int 1)], .fcn [(.int 1, .int 1), (.int 2, .int 2)], .fcn [(.int 1, .int 2), (.int 2, .int 1)], .fcn [(.int 1, .int 2), (.int 2, .int 2)]]
-- world vs_RangeAt1 = [.int 1, .int 2]
-- world vs_FiltAt1 = [.int 1, .int 2]
#guard /- h_v_CupAt1 -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] 12 none none).ev .empty [] (.op "\\cup" [.name "Procs", .op "{}" [.int 0]]))
  [.int 0, .int 1, .int 2]
#guard /- h_ok -/ modOk? fragKinds [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] (timeless temporals D) ["done"] [] []
#guard /- h_set_CupAt1 -/ setE? fragKinds (opsOf (timeless temporals D) []) [] (.op "\\cup" [.name "Procs", .op "{}" [.int 0]])
#guard /- h_ev_CupAt1 -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.op "\\cup" [.name "Procs", .op "{}" [.int 0]]))
  [.int 0, .int 1, .int 2]
#guard /- h_v_CrossAt1 -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] 12 none none).ev .empty [] (.op "\\X" [.name "Procs", .name "Procs"]))
  [.fcn [(.int 1, .int 1), (.int 2, .int 1)], .fcn [(.int 1, .int 1), (.int 2, .int 2)], .fcn [(.int 1, .int 2), (.int 2, .int 1)], .fcn [(.int 1, .int 2), (.int 2, .int 2)]]
#guard /- h_set_CrossAt1 -/ setE? fragKinds (opsOf (timeless temporals D) []) [] (.op "\\X" [.name "Procs", .name "Procs"])
#guard /- h_ev_CrossAt1 -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.op "\\X" [.name "Procs", .name "Procs"]))
  [.fcn [(.int 1, .int 1), (.int 2, .int 1)], .fcn [(.int 1, .int 1), (.int 2, .int 2)], .fcn [(.int 1, .int 2), (.int 2, .int 1)], .fcn [(.int 1, .int 2), (.int 2, .int 2)]]
#guard /- h_v_RangeAt1 -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] 12 none none).ev .empty [] (.op ".." [.int 1, .name "N"]))
  [.int 1, .int 2]
#guard /- h_set_RangeAt1 -/ setE? fragKinds (opsOf (timeless temporals D) []) [] (.op ".." [.int 1, .name "N"])
#guard /- h_ev_RangeAt1 -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.op ".." [.int 1, .name "N"]))
  [.int 1, .int 2]
#guard /- h_v_FiltAt1 -/ Premise.gives ((toLtlWorld [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] 12 none none).ev .empty [] (.bind (.filter) "q" (.name "Procs") (.op "#" [.name "q", .int 0])))
  [.int 1, .int 2]
#guard /- h_set_FiltAt1 -/ setE? fragKinds (opsOf (timeless temporals D) []) [] (.bind (.filter) "q" (.name "Procs") (.op "#" [.name "q", .int 0]))
#guard /- h_ev_FiltAt1 -/ Premise.gives ((tie Oracle.exec (modWorld [("Procs", (.set [.int 1, .int 2])), ("N", (.int 2))] (timeless temporals D) ["done"]) 12).ev (.mk [] none true) [] (.bind (.filter) "q" (.name "Procs") (.op "#" [.name "q", .int 0])))
  [.int 1, .int 2]
-- end premises
end FairInlineBad
