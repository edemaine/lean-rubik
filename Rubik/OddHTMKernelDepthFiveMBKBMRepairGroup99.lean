module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch19
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup99 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart176 ++
  depthFiveMBKBMRepairPart177

theorem depthFiveMBKBMRepairGroup99_checked :
    depthFiveMBKBMRepairGroup99.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup99, List.all_append, depthFiveMBKBMRepairPart176_checked, depthFiveMBKBMRepairPart177_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
