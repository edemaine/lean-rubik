module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch29
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup145 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart256 ++
  depthFiveMBKBMRepairPart257 ++
  depthFiveMBKBMRepairPart258 ++
  depthFiveMBKBMRepairPart259 ++
  depthFiveMBKBMRepairPart260 ++
  depthFiveMBKBMRepairPart261

theorem depthFiveMBKBMRepairGroup145_checked :
    depthFiveMBKBMRepairGroup145.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup145, List.all_append, depthFiveMBKBMRepairPart256_checked, depthFiveMBKBMRepairPart257_checked, depthFiveMBKBMRepairPart258_checked, depthFiveMBKBMRepairPart259_checked, depthFiveMBKBMRepairPart260_checked, depthFiveMBKBMRepairPart261_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
