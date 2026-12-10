import AsyncBO

/-!
# Verification certificate

This file is a Lake build target.  `lake build` fails unless every `#print axioms` below reports
exactly the three standard axioms of Lean's classical logic (`propext`, `Classical.choice`,
`Quot.sound`).  In particular an unfinished proof anywhere in the dependency cone of these
theorems would show up as `sorryAx` and break the build.

The final result is `GP.bayesSimpleRegret_le_ucb_cube_random`; the others are the intermediate
forms (finite search space, general measurable domain, unit cube with a deterministic schedule).
-/

/--
info: 'GP.bayesSimpleRegret_le_ucb_cube_random' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GP.bayesSimpleRegret_le_ucb_cube_random

/--
info: 'GP.IsAdaptiveDesign.bayesSimpleRegret_le_ucb_cube_of_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GP.IsAdaptiveDesign.bayesSimpleRegret_le_ucb_cube_of_fderiv

/--
info: 'GP.IsAdaptiveDesign.bayesSimpleRegret_le_ucb_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GP.IsAdaptiveDesign.bayesSimpleRegret_le_ucb_cube

/--
info: 'GP.IsAdaptiveDesign.bayesSimpleRegret_le_ucb'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GP.IsAdaptiveDesign.bayesSimpleRegret_le_ucb'

/--
info: 'GP.IsAdaptiveDesign.bayesSimpleRegret_le_ucb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GP.IsAdaptiveDesign.bayesSimpleRegret_le_ucb
