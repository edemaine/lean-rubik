module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch82
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup383 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart686 ++
  depthFiveMBKBMRepairPart687

theorem depthFiveMBKBMRepairGroup383_checked :
    depthFiveMBKBMRepairGroup383.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup383, List.all_append, depthFiveMBKBMRepairPart686_checked, depthFiveMBKBMRepairPart687_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
