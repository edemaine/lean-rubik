module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch2
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup26 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart42 ++
  depthFiveMBKBMRepairPart43

theorem depthFiveMBKBMRepairGroup26_checked :
    depthFiveMBKBMRepairGroup26.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup26, List.all_append, depthFiveMBKBMRepairPart42_checked, depthFiveMBKBMRepairPart43_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
