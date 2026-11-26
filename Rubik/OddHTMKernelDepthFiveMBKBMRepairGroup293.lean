module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch62
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup293 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart526 ++
  depthFiveMBKBMRepairPart527

theorem depthFiveMBKBMRepairGroup293_checked :
    depthFiveMBKBMRepairGroup293.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup293, List.all_append, depthFiveMBKBMRepairPart526_checked, depthFiveMBKBMRepairPart527_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
