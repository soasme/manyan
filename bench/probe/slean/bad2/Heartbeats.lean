-- A tactic in the style of `tla_close` (`syntax` with `macro_rules`, `first | ...`) that proves a true statement only past a
-- low heartbeat limit: `plant` (limit 200) must fail with the limit error, `ctl` (limit 4000000) must pass.
syntax "heavy_close" : tactic
macro_rules
  | `(tactic| heavy_close) => `(tactic| first | omega | (simp only [hbAll, List.all_range_succ]; omega) | decide)

def hbAll (n : Nat) : Bool := (List.range n).all fun i => i + 1 > i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200 in
theorem plant : hbAll 3000 = true := by heavy_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ctl : hbAll 3000 = true := by heavy_close
#assert_axioms plant
