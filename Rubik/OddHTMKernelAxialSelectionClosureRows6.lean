module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRowsGroup24_checked : checkOrbitRowsGroup 24 = true := by
  decide +kernel

theorem orbitRowsGroup25_checked : checkOrbitRowsGroup 25 = true := by
  decide +kernel

theorem orbitRowsGroup26_checked : checkOrbitRowsGroup 26 = true := by
  decide +kernel

theorem orbitRowsGroup27_checked : checkOrbitRowsGroup 27 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
