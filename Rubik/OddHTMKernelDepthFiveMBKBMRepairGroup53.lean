module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch9
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup53 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart99 ++
  depthFiveMBKBMRepairPart100

theorem depthFiveMBKBMRepairGroup53_checked :
    depthFiveMBKBMRepairGroup53.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup53, List.all_append, depthFiveMBKBMRepairPart99_checked, depthFiveMBKBMRepairPart100_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
