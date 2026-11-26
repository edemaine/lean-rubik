module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch72
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup334 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart600 ++
  depthFiveMBKBMRepairPart601

theorem depthFiveMBKBMRepairGroup334_checked :
    depthFiveMBKBMRepairGroup334.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup334, List.all_append, depthFiveMBKBMRepairPart600_checked, depthFiveMBKBMRepairPart601_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
