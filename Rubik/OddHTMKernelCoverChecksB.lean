module

public import Rubik.OddHTMKernelCoverReplay
import Mathlib.Tactic

/-! Check one batch of edge-cover bitmaps. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverCheckB (i : Fin 45) :
    coverCheck (Fin.ofNat 495 (45 + i.val)) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverChunkB (i : Fin 9) :
    coverChunk (Fin.ofNat 96 (9 + i.val)) = true := by
  fin_cases i <;> decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
