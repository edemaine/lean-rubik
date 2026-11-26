module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch64
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup299 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart537 ++
  depthFiveMBKBMRepairPart538

theorem depthFiveMBKBMRepairGroup299_checked :
    depthFiveMBKBMRepairGroup299.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup299, List.all_append, depthFiveMBKBMRepairPart537_checked, depthFiveMBKBMRepairPart538_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
