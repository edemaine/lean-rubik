module

public import Rubik.OddHTMKernelCoverReplay
import Mathlib.Tactic

/-! Check one batch of edge-cover bitmaps. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverCheckE (i : Fin 45) :
    coverCheck (Fin.ofNat 495 (180 + i.val)) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverChunkE (i : Fin 9) :
    coverChunk (Fin.ofNat 96 (36 + i.val)) = true := by
  fin_cases i <;> decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
