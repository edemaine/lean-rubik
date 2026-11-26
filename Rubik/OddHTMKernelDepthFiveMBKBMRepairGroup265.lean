module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch55
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup265 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart469 ++
  depthFiveMBKBMRepairPart470

theorem depthFiveMBKBMRepairGroup265_checked :
    depthFiveMBKBMRepairGroup265.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup265, List.all_append, depthFiveMBKBMRepairPart469_checked, depthFiveMBKBMRepairPart470_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
