module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRowsGroup4_checked : checkOrbitRowsGroup 4 = true := by
  decide +kernel

theorem orbitRowsGroup5_checked : checkOrbitRowsGroup 5 = true := by
  decide +kernel

theorem orbitRowsGroup6_checked : checkOrbitRowsGroup 6 = true := by
  decide +kernel

theorem orbitRowsGroup7_checked : checkOrbitRowsGroup 7 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
