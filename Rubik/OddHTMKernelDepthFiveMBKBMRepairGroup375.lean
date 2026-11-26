module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch81
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup375 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart676 ++
  depthFiveMBKBMRepairPart677

theorem depthFiveMBKBMRepairGroup375_checked :
    depthFiveMBKBMRepairGroup375.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup375, List.all_append, depthFiveMBKBMRepairPart676_checked, depthFiveMBKBMRepairPart677_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
