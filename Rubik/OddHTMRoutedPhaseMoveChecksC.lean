module

public import Rubik.OddHTMRoutedPhaseMoveData
import Mathlib.Tactic

/-! Check the edge permutation route for move 3. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem edgeChunksC_checked (b : Fin 21) :
    recordedMoves[2].checkEdgeChunk b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
