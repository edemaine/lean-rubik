module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch67
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup316 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart564 ++
  depthFiveMBKBMRepairPart565

theorem depthFiveMBKBMRepairGroup316_checked :
    depthFiveMBKBMRepairGroup316.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup316, List.all_append, depthFiveMBKBMRepairPart564_checked, depthFiveMBKBMRepairPart565_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
