#!/usr/bin/env python3
"""What tlapsbench.py counts as proved.  Run from the repository root."""
import subprocess
from tlapsbench import counted

# locks/Peterson, where a step timed out: the kernel rejected IndInvariant_steps
# (unknown constant), which Lean kept as an axiom, with no sorryAx
LOG = """\
'Peterson.IndInvariant_holds' depends on axioms: [propext, Classical.choice, Peterson.IndInvariant_steps, Quot.sound]
'Peterson.Typing_holds' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Peterson.Refinement_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
"""
assert counted(LOG) == ["Refinement"], counted(LOG)

# the same with Lean itself: `step` runs out of depth and is never added
LEAN = """\
def slow : Nat → Nat
  | 0 => 0
  | n + 1 => slow n + 1
set_option maxRecDepth 60 in
theorem step_holds : slow 5000 = 5000 := rfl
theorem top_holds : slow 5000 = 5000 ∧ True := ⟨step_holds, trivial⟩
theorem fine_holds : (True ∧ True) = True := propext (and_self_iff)
#print axioms step_holds
#print axioms top_holds
#print axioms fine_holds
"""
log = subprocess.run(["lake", "env", "lean", "--stdin"], input=LEAN, capture_output=True, text=True).stdout
assert "unknown constant 'step_holds'" in log, log
assert counted(log) == ["fine"], log
