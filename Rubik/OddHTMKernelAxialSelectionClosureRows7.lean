module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRowsGroup28_checked : checkOrbitRowsGroup 28 = true := by
  decide +kernel

theorem orbitRowsGroup29_checked : checkOrbitRowsGroup 29 = true := by
  decide +kernel

theorem orbitRowsGroup30_checked : checkOrbitRowsGroup 30 = true := by
  decide +kernel

theorem orbitRowsGroup31_checked : checkOrbitRowsGroup 31 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
