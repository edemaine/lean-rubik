module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch69
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch70
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup328 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart582 ++
  depthFiveMBKBMRepairPart583 ++
  depthFiveMBKBMRepairPart584 ++
  depthFiveMBKBMRepairPart585

theorem depthFiveMBKBMRepairGroup328_checked :
    depthFiveMBKBMRepairGroup328.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup328, List.all_append, depthFiveMBKBMRepairPart582_checked, depthFiveMBKBMRepairPart583_checked, depthFiveMBKBMRepairPart584_checked, depthFiveMBKBMRepairPart585_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
