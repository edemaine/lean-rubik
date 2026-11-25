module

public import Rubik.OddHTMKernelCoverReplay
import Mathlib.Tactic

/-! Check one batch of edge-cover bitmaps. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverCheckD (i : Fin 45) :
    coverCheck (Fin.ofNat 495 (135 + i.val)) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverChunkD (i : Fin 9) :
    coverChunk (Fin.ofNat 96 (27 + i.val)) = true := by
  fin_cases i <;> decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
