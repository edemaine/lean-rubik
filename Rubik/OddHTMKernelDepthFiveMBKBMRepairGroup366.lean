module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch79
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch80
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup366 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart659 ++
  depthFiveMBKBMRepairPart660 ++
  depthFiveMBKBMRepairPart661 ++
  depthFiveMBKBMRepairPart662 ++
  depthFiveMBKBMRepairPart663 ++
  depthFiveMBKBMRepairPart664 ++
  depthFiveMBKBMRepairPart665

theorem depthFiveMBKBMRepairGroup366_checked :
    depthFiveMBKBMRepairGroup366.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup366, List.all_append, depthFiveMBKBMRepairPart659_checked, depthFiveMBKBMRepairPart660_checked, depthFiveMBKBMRepairPart661_checked, depthFiveMBKBMRepairPart662_checked, depthFiveMBKBMRepairPart663_checked, depthFiveMBKBMRepairPart664_checked, depthFiveMBKBMRepairPart665_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
