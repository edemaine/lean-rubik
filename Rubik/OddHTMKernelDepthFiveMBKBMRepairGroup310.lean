module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch65
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch66
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup310 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart550 ++
  depthFiveMBKBMRepairPart551 ++
  depthFiveMBKBMRepairPart552 ++
  depthFiveMBKBMRepairPart553 ++
  depthFiveMBKBMRepairPart554 ++
  depthFiveMBKBMRepairPart555

theorem depthFiveMBKBMRepairGroup310_checked :
    depthFiveMBKBMRepairGroup310.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup310, List.all_append, depthFiveMBKBMRepairPart550_checked, depthFiveMBKBMRepairPart551_checked, depthFiveMBKBMRepairPart552_checked, depthFiveMBKBMRepairPart553_checked, depthFiveMBKBMRepairPart554_checked, depthFiveMBKBMRepairPart555_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
