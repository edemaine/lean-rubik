module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch30
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup151 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart267 ++
  depthFiveMBKBMRepairPart268

theorem depthFiveMBKBMRepairGroup151_checked :
    depthFiveMBKBMRepairGroup151.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup151, List.all_append, depthFiveMBKBMRepairPart267_checked, depthFiveMBKBMRepairPart268_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
