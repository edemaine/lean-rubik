module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch71
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup333 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart598 ++
  depthFiveMBKBMRepairPart599

theorem depthFiveMBKBMRepairGroup333_checked :
    depthFiveMBKBMRepairGroup333.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup333, List.all_append, depthFiveMBKBMRepairPart598_checked, depthFiveMBKBMRepairPart599_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
