module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch56
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup268 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart473 ++
  depthFiveMBKBMRepairPart474 ++
  depthFiveMBKBMRepairPart475 ++
  depthFiveMBKBMRepairPart476 ++
  depthFiveMBKBMRepairPart477

theorem depthFiveMBKBMRepairGroup268_checked :
    depthFiveMBKBMRepairGroup268.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup268, List.all_append, depthFiveMBKBMRepairPart473_checked, depthFiveMBKBMRepairPart474_checked, depthFiveMBKBMRepairPart475_checked, depthFiveMBKBMRepairPart476_checked, depthFiveMBKBMRepairPart477_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
