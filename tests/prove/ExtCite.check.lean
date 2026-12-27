-- the module's own unnamed theorem is `thm2`, as without the extended module's theorem
#check @ExtCite.thm2_holds
-- the cited theorem of the extended module reaches `Two` and the theorem rests on no `sorry`
/-- info: 'ExtCite.Two_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExtCite.Two_holds
