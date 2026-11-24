module

public import Rubik.OddHTMEdgeDistances
public meta import Rubik.OddHTMEdgeDistances
import Mathlib.Tactic

/-! Certify the generated edge-only phase-one estimate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 16384 in
theorem generatedEdgeDistances_checked : checkEdgeDistances generateEdgeDistances = true := by
  decide +native

theorem generatedEdgePruning_lower_bound (w u : List Turn)
    (hgoal : phaseOne (eval action (w ++ u)) = phaseOne 1) :
    edgePruningEstimate generateEdgeDistances (phaseOne (eval action w)) ≤ u.length :=
  edgePruningEstimate_lower_bound generatedEdgeDistances_checked w u hgoal

end Rubik.Cube.Odd.HTM
