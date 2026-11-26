module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch70
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch71
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup330 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart588 ++
  depthFiveMBKBMRepairPart589 ++
  depthFiveMBKBMRepairPart590 ++
  depthFiveMBKBMRepairPart591 ++
  depthFiveMBKBMRepairPart592

theorem depthFiveMBKBMRepairGroup330_checked :
    depthFiveMBKBMRepairGroup330.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup330, List.all_append, depthFiveMBKBMRepairPart588_checked, depthFiveMBKBMRepairPart589_checked, depthFiveMBKBMRepairPart590_checked, depthFiveMBKBMRepairPart591_checked, depthFiveMBKBMRepairPart592_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
