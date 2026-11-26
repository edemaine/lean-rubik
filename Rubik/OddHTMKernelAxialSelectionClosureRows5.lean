module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRowsGroup20_checked : checkOrbitRowsGroup 20 = true := by
  decide +kernel

theorem orbitRowsGroup21_checked : checkOrbitRowsGroup 21 = true := by
  decide +kernel

theorem orbitRowsGroup22_checked : checkOrbitRowsGroup 22 = true := by
  decide +kernel

theorem orbitRowsGroup23_checked : checkOrbitRowsGroup 23 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
