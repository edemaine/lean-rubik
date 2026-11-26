module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch54
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup261 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart459 ++
  depthFiveMBKBMRepairPart460

theorem depthFiveMBKBMRepairGroup261_checked :
    depthFiveMBKBMRepairGroup261.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup261, List.all_append, depthFiveMBKBMRepairPart459_checked, depthFiveMBKBMRepairPart460_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
