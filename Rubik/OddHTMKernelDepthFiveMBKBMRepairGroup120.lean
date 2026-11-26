module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch24
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup120 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart216 ++
  depthFiveMBKBMRepairPart217

theorem depthFiveMBKBMRepairGroup120_checked :
    depthFiveMBKBMRepairGroup120.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup120, List.all_append, depthFiveMBKBMRepairPart216_checked, depthFiveMBKBMRepairPart217_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
