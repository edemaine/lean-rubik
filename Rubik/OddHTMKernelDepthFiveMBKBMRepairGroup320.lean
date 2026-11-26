module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch68
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup320 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart569 ++
  depthFiveMBKBMRepairPart570 ++
  depthFiveMBKBMRepairPart571 ++
  depthFiveMBKBMRepairPart572 ++
  depthFiveMBKBMRepairPart573 ++
  depthFiveMBKBMRepairPart574

theorem depthFiveMBKBMRepairGroup320_checked :
    depthFiveMBKBMRepairGroup320.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup320, List.all_append, depthFiveMBKBMRepairPart569_checked, depthFiveMBKBMRepairPart570_checked, depthFiveMBKBMRepairPart571_checked, depthFiveMBKBMRepairPart572_checked, depthFiveMBKBMRepairPart573_checked, depthFiveMBKBMRepairPart574_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
