module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch70
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup329 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart586 ++
  depthFiveMBKBMRepairPart587

theorem depthFiveMBKBMRepairGroup329_checked :
    depthFiveMBKBMRepairGroup329.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup329, List.all_append, depthFiveMBKBMRepairPart586_checked, depthFiveMBKBMRepairPart587_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
