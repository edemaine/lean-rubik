module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch43
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup205 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart370 ++
  depthFiveMBKBMRepairPart371

theorem depthFiveMBKBMRepairGroup205_checked :
    depthFiveMBKBMRepairGroup205.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup205, List.all_append, depthFiveMBKBMRepairPart370_checked, depthFiveMBKBMRepairPart371_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
