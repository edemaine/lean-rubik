module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch37
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup181 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart322 ++
  depthFiveMBKBMRepairPart323

theorem depthFiveMBKBMRepairGroup181_checked :
    depthFiveMBKBMRepairGroup181.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup181, List.all_append, depthFiveMBKBMRepairPart322_checked, depthFiveMBKBMRepairPart323_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
