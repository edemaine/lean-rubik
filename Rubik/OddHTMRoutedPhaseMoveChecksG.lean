module

public import Rubik.OddHTMRoutedPhaseMoveData
import Mathlib.Tactic

/-! Check the edge permutation route for move 7. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem edgeChunksG_checked (b : Fin 21) :
    recordedMoves[6].checkEdgeChunk b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
