module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch77
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch78
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup359 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart647 ++
  depthFiveMBKBMRepairPart648

theorem depthFiveMBKBMRepairGroup359_checked :
    depthFiveMBKBMRepairGroup359.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup359, List.all_append, depthFiveMBKBMRepairPart647_checked, depthFiveMBKBMRepairPart648_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
