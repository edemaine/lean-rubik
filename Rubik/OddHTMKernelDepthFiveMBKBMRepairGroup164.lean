module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch33
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup164 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart291 ++
  depthFiveMBKBMRepairPart292

theorem depthFiveMBKBMRepairGroup164_checked :
    depthFiveMBKBMRepairGroup164.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup164, List.all_append, depthFiveMBKBMRepairPart291_checked, depthFiveMBKBMRepairPart292_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
