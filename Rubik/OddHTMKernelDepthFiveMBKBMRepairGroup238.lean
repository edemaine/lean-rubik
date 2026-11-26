module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch49
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup238 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart419 ++
  depthFiveMBKBMRepairPart420 ++
  depthFiveMBKBMRepairPart421 ++
  depthFiveMBKBMRepairPart422

theorem depthFiveMBKBMRepairGroup238_checked :
    depthFiveMBKBMRepairGroup238.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup238, List.all_append, depthFiveMBKBMRepairPart419_checked, depthFiveMBKBMRepairPart420_checked, depthFiveMBKBMRepairPart421_checked, depthFiveMBKBMRepairPart422_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
