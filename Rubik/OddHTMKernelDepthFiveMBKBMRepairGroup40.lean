module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch5
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup40 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart71 ++
  depthFiveMBKBMRepairPart72

theorem depthFiveMBKBMRepairGroup40_checked :
    depthFiveMBKBMRepairGroup40.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup40, List.all_append, depthFiveMBKBMRepairPart71_checked, depthFiveMBKBMRepairPart72_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
