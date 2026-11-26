module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRowsGroup12_checked : checkOrbitRowsGroup 12 = true := by
  decide +kernel

theorem orbitRowsGroup13_checked : checkOrbitRowsGroup 13 = true := by
  decide +kernel

theorem orbitRowsGroup14_checked : checkOrbitRowsGroup 14 = true := by
  decide +kernel

theorem orbitRowsGroup15_checked : checkOrbitRowsGroup 15 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
