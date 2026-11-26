module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch81
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch82
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup377 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart679 ++
  depthFiveMBKBMRepairPart680

theorem depthFiveMBKBMRepairGroup377_checked :
    depthFiveMBKBMRepairGroup377.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup377, List.all_append, depthFiveMBKBMRepairPart679_checked, depthFiveMBKBMRepairPart680_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
