module

public import Rubik.OddHTMChainData
import Mathlib.Tactic

/-! Native checks used by the earlier chain-search experiments. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 16384 in
theorem cubeChain_verified : verifies cubeChain turns 43252003274489856000 = true := by
  decide +native

set_option maxRecDepth 16384 in
theorem phaseTwoChain_verified : verifies phaseTwoChain phaseTwoMoves 19508428800 = true := by
  decide +native

theorem cubeGroup_products (p : PositionPerm) : p ∈ cubeGroup ↔ p ∈ cubeChain.products := by
  have h : cubeGroup = cubeChain.generated := chainGroup_eq cubeChain_verified
  have hcheck : cubeChain.check = true := by
    have h := cubeChain_verified
    simp only [verifies, Bool.and_eq_true] at h
    exact h.1.1.1
  rw [h, cubeChain.products_eq_generated hcheck p]

end Rubik.Cube.Odd.HTM
