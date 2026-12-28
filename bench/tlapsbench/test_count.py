#!/usr/bin/env python3
"""What tlapsbench.py counts as built and as proved.  Run from the repository root."""
import os, subprocess, tempfile
from tlapsbench import TIMING_LIMITED, compiled, counted, sh, totals

PANIC = "INTERNAL PANIC: out of memory\n"
OK = "'M.Safety_holds' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
SORRY = """\
m.lean:12:8: warning: declaration uses 'sorry'
'M.Safety_holds' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
"""
# locks/Peterson, where a step timed out: the kernel rejected IndInvariant_steps
# (unknown constant), which Lean kept as an axiom, with no sorryAx
AXIOM = """\
m.lean:4294:8: error: (kernel) unknown constant 'Peterson.IndInvariant_12_22'
'Peterson.IndInvariant_holds' depends on axioms: [propext, Classical.choice, Peterson.IndInvariant_steps, Quot.sound]
'Peterson.Typing_holds' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Peterson.Refinement_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
"""
PETERSON = ["IndInvariant", "Typing", "Refinement"]

# (lean's exit, its log, the theorems asked about): status, proved, open steps
CASES = [
    ((0, OK, ["Safety"]), ("ok", ["Safety"], 0)),
    ((0, SORRY, ["Safety"]), ("ok", [], 1)),
    ((1, AXIOM, PETERSON), ("errors", ["Refinement"], 0)),
    ((1, "m.lean:3:0: error: unknown identifier 'tla'\n", ["Safety"]), ("errors", [], 0)),
    ((1, "", ["Safety"]), ("errors", [], 0)),
    ((0, "", ["Safety"]), ("errors", [], 0)),       # exit 0, a theorem's axioms missing
    ((-9, "", ["Safety"]), ("killed", [], None)),   # no error line
    ((134, SORRY, ["Safety"]), ("killed", [], None)),
    ((1, PANIC, ["Safety"]), ("killed", [], None)),
    (("timeout", SORRY, ["Safety"]), ("timeout", [], None)),
]
rows = []
for args, want in CASES:
    row = compiled(*args)
    got = (row["compile"], row["proved"], row["open_steps"])
    assert got == want, (args, got)
    rows.append(row | {"name": "M.tla", "static": "OK"})
rows.append({"name": "M.tla", "static": "OK", "compile": "no-file", "open_steps": None})
t = totals(rows)
assert (t["open_steps"], t["open_unknown"], t["generated"], t["not_generated"]) == (1, 5, 10, 1), t

limited = {"name": next(iter(TIMING_LIMITED)), "static": "OK", "theorems": 2, "proved": ["A", "B"], "compile": "ok", "open_steps": 3}
u = totals(rows + [limited])
assert u == t | {"modules": t["modules"] + 1, "generated": t["generated"] + 1, "timing_limited_proved": 2}, u

# an extended module's theorem, `Ext`, is neither proved here nor its step open here
text = "theorem Ext_1_2 : A := by\n  sorry\ntheorem Ext_holds : A := x\ntheorem Ext : A := by\n  sorry\ntheorem Own_3_4 : B := by\n  sorry\n"
log = "m.lean:1:8: warning: declaration uses `sorry`\nm.lean:4:8: warning: declaration uses `sorry`\nm.lean:6:8: warning: declaration uses `sorry`\n'M.Ext_holds' depends on axioms: [propext]\n'M.Own_holds' depends on axioms: [propext]\n"
row = compiled(0, log, ["Ext", "Own"], text, {"Own"})
assert (row["proved"], row["open_steps"]) == (["Own"], 1), row

# a real process killed
with tempfile.TemporaryDirectory() as tmp:
    code, _, _ = sh(["sh", "-c", "kill -9 $$"], 10, os.path.join(tmp, "log"))
assert compiled(code, "", ["Safety"])["compile"] == "killed", code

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
