module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch2
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup30 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart47 ++
  depthFiveMBKBMRepairPart48

theorem depthFiveMBKBMRepairGroup30_checked :
    depthFiveMBKBMRepairGroup30.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup30, List.all_append, depthFiveMBKBMRepairPart47_checked, depthFiveMBKBMRepairPart48_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
