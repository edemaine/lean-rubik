module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup46 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart81 ++
  depthFiveMBKBMRepairPart82

theorem depthFiveMBKBMRepairGroup46_checked :
    depthFiveMBKBMRepairGroup46.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup46, List.all_append, depthFiveMBKBMRepairPart81_checked, depthFiveMBKBMRepairPart82_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
