module

public import Rubik.OddHTMKernelAxialSelectionClosureSlices
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbitRowsGroup16_checked : checkOrbitRowsGroup 16 = true := by
  decide +kernel

theorem orbitRowsGroup17_checked : checkOrbitRowsGroup 17 = true := by
  decide +kernel

theorem orbitRowsGroup18_checked : checkOrbitRowsGroup 18 = true := by
  decide +kernel

theorem orbitRowsGroup19_checked : checkOrbitRowsGroup 19 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
