module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch10
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup59 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart107 ++
  depthFiveMBKBMRepairPart108

theorem depthFiveMBKBMRepairGroup59_checked :
    depthFiveMBKBMRepairGroup59.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup59, List.all_append, depthFiveMBKBMRepairPart107_checked, depthFiveMBKBMRepairPart108_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
