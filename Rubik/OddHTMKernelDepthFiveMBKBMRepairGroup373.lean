module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch81
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup373 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart673 ++
  depthFiveMBKBMRepairPart674

theorem depthFiveMBKBMRepairGroup373_checked :
    depthFiveMBKBMRepairGroup373.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup373, List.all_append, depthFiveMBKBMRepairPart673_checked, depthFiveMBKBMRepairPart674_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
