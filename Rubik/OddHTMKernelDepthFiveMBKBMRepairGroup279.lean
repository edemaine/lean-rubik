module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch58
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup279 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart494 ++
  depthFiveMBKBMRepairPart495

theorem depthFiveMBKBMRepairGroup279_checked :
    depthFiveMBKBMRepairGroup279.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup279, List.all_append, depthFiveMBKBMRepairPart494_checked, depthFiveMBKBMRepairPart495_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
