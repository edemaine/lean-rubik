module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch56
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup269 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart478 ++
  depthFiveMBKBMRepairPart479

theorem depthFiveMBKBMRepairGroup269_checked :
    depthFiveMBKBMRepairGroup269.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup269, List.all_append, depthFiveMBKBMRepairPart478_checked, depthFiveMBKBMRepairPart479_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
