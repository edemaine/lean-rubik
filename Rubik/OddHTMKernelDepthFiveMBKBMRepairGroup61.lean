module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch10
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup61 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart110 ++
  depthFiveMBKBMRepairPart111

theorem depthFiveMBKBMRepairGroup61_checked :
    depthFiveMBKBMRepairGroup61.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup61, List.all_append, depthFiveMBKBMRepairPart110_checked, depthFiveMBKBMRepairPart111_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
