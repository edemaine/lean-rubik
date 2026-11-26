module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch45
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup211 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart384 ++
  depthFiveMBKBMRepairPart385

theorem depthFiveMBKBMRepairGroup211_checked :
    depthFiveMBKBMRepairGroup211.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup211, List.all_append, depthFiveMBKBMRepairPart384_checked, depthFiveMBKBMRepairPart385_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
