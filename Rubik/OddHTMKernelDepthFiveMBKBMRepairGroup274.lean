module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch57
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup274 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart485 ++
  depthFiveMBKBMRepairPart486

theorem depthFiveMBKBMRepairGroup274_checked :
    depthFiveMBKBMRepairGroup274.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup274, List.all_append, depthFiveMBKBMRepairPart485_checked, depthFiveMBKBMRepairPart486_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
