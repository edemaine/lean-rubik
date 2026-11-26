module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch64
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup300 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart539 ++
  depthFiveMBKBMRepairPart540

theorem depthFiveMBKBMRepairGroup300_checked :
    depthFiveMBKBMRepairGroup300.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup300, List.all_append, depthFiveMBKBMRepairPart539_checked, depthFiveMBKBMRepairPart540_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
