module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch26
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup132 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart236 ++
  depthFiveMBKBMRepairPart237

theorem depthFiveMBKBMRepairGroup132_checked :
    depthFiveMBKBMRepairGroup132.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup132, List.all_append, depthFiveMBKBMRepairPart236_checked, depthFiveMBKBMRepairPart237_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
