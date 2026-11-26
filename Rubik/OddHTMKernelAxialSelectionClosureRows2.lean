module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRowsGroup8_checked : checkOrbitRowsGroup 8 = true := by
  decide +kernel

theorem orbitRowsGroup9_checked : checkOrbitRowsGroup 9 = true := by
  decide +kernel

theorem orbitRowsGroup10_checked : checkOrbitRowsGroup 10 = true := by
  decide +kernel

theorem orbitRowsGroup11_checked : checkOrbitRowsGroup 11 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
