module

public import Rubik.OddHTMKernelFourTurnAxialData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem axialFourthHints15_checked (b : Fin 18) : checkAxialFourthHints 15 b = true := by
  fin_cases b <;> decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
