module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch80
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup367 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart666 ++
  depthFiveMBKBMRepairPart667

theorem depthFiveMBKBMRepairGroup367_checked :
    depthFiveMBKBMRepairGroup367.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup367, List.all_append, depthFiveMBKBMRepairPart666_checked, depthFiveMBKBMRepairPart667_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
