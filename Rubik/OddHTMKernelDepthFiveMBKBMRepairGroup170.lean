module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch34
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup170 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart298 ++
  depthFiveMBKBMRepairPart299 ++
  depthFiveMBKBMRepairPart300 ++
  depthFiveMBKBMRepairPart301 ++
  depthFiveMBKBMRepairPart302 ++
  depthFiveMBKBMRepairPart303

theorem depthFiveMBKBMRepairGroup170_checked :
    depthFiveMBKBMRepairGroup170.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup170, List.all_append, depthFiveMBKBMRepairPart298_checked, depthFiveMBKBMRepairPart299_checked, depthFiveMBKBMRepairPart300_checked, depthFiveMBKBMRepairPart301_checked, depthFiveMBKBMRepairPart302_checked, depthFiveMBKBMRepairPart303_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
