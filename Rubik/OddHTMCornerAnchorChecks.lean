module

public import Rubik.OddHTMCornerAnchorChecksX
public import Rubik.OddHTMCornerAnchorChecksY
public import Rubik.OddHTMCornerAnchorChecksZ
import Mathlib.Tactic

/-! Assemble the independently verified batches of anchored corner states. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Checks

theorem allPredecessors_checked (t : Fin 9) (b : Fin 70) :
    predecessorCheck t b = true := by
  fin_cases t
  · exact predecessorX_checked 0 b
  · exact predecessorX_checked 1 b
  · exact predecessorX_checked 2 b
  · exact predecessorY_checked 0 b
  · exact predecessorY_checked 1 b
  · exact predecessorY_checked 2 b
  · exact predecessorZ_checked 0 b
  · exact predecessorZ_checked 1 b
  · exact predecessorZ_checked 2 b

theorem allRoutes_checked (t : Fin 9) : routeCheck t = true := by
  fin_cases t
  · exact routesX_checked 0
  · exact routesX_checked 1
  · exact routesX_checked 2
  · exact routesY_checked 0
  · exact routesY_checked 1
  · exact routesY_checked 2
  · exact routesZ_checked 0
  · exact routesZ_checked 1
  · exact routesZ_checked 2

theorem allLayers_checked (d : Fin 11) (b : Fin 70) : checkedLayer d b = true := by
  fin_cases d
  · exact anchorLayer0_checked b
  · exact anchorLayer1_checked b
  · exact anchorLayer2_checked b
  · exact anchorLayer3_checked b
  · exact anchorLayer4_checked b
  · exact anchorLayer5_checked b
  · exact anchorLayer6_checked b
  · exact anchorLayer7_checked b
  · exact anchorLayer8_checked b
  · exact anchorLayer9_checked b
  · exact anchorLayer10_checked b

end Rubik.Cube.Odd.HTM.CornerAnchor.Checks
