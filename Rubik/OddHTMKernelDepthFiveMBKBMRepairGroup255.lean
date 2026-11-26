module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch53
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup255 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart452 ++
  depthFiveMBKBMRepairPart453

theorem depthFiveMBKBMRepairGroup255_checked :
    depthFiveMBKBMRepairGroup255.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup255, List.all_append, depthFiveMBKBMRepairPart452_checked, depthFiveMBKBMRepairPart453_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
