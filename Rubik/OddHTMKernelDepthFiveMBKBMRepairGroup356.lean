module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch77
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup356 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart640 ++
  depthFiveMBKBMRepairPart641 ++
  depthFiveMBKBMRepairPart642 ++
  depthFiveMBKBMRepairPart643 ++
  depthFiveMBKBMRepairPart644

theorem depthFiveMBKBMRepairGroup356_checked :
    depthFiveMBKBMRepairGroup356.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup356, List.all_append, depthFiveMBKBMRepairPart640_checked, depthFiveMBKBMRepairPart641_checked, depthFiveMBKBMRepairPart642_checked, depthFiveMBKBMRepairPart643_checked, depthFiveMBKBMRepairPart644_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
