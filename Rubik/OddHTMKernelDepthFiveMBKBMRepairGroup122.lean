module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch24
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup122 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart219 ++
  depthFiveMBKBMRepairPart220

theorem depthFiveMBKBMRepairGroup122_checked :
    depthFiveMBKBMRepairGroup122.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup122, List.all_append, depthFiveMBKBMRepairPart219_checked, depthFiveMBKBMRepairPart220_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
