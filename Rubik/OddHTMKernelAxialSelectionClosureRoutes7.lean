module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRouteGroup7_checked (g : Fin 3) :
    checkOrbitRouteGroup g 7 = true := by
  fin_cases g <;> decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
