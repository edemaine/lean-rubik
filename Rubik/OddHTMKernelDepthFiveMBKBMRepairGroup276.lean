module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch58
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup276 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart488 ++
  depthFiveMBKBMRepairPart489

theorem depthFiveMBKBMRepairGroup276_checked :
    depthFiveMBKBMRepairGroup276.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup276, List.all_append, depthFiveMBKBMRepairPart488_checked, depthFiveMBKBMRepairPart489_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
