module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch76
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup353 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart635 ++
  depthFiveMBKBMRepairPart636 ++
  depthFiveMBKBMRepairPart637

theorem depthFiveMBKBMRepairGroup353_checked :
    depthFiveMBKBMRepairGroup353.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup353, List.all_append, depthFiveMBKBMRepairPart635_checked, depthFiveMBKBMRepairPart636_checked, depthFiveMBKBMRepairPart637_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
