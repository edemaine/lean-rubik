module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRowsGroup0_checked : checkOrbitRowsGroup 0 = true := by
  decide +kernel

theorem orbitRowsGroup1_checked : checkOrbitRowsGroup 1 = true := by
  decide +kernel

theorem orbitRowsGroup2_checked : checkOrbitRowsGroup 2 = true := by
  decide +kernel

theorem orbitRowsGroup3_checked : checkOrbitRowsGroup 3 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
