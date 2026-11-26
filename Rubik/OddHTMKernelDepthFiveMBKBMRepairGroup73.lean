module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch13
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup73 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart133 ++
  depthFiveMBKBMRepairPart134 ++
  depthFiveMBKBMRepairPart135

theorem depthFiveMBKBMRepairGroup73_checked :
    depthFiveMBKBMRepairGroup73.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup73, List.all_append, depthFiveMBKBMRepairPart133_checked, depthFiveMBKBMRepairPart134_checked, depthFiveMBKBMRepairPart135_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
