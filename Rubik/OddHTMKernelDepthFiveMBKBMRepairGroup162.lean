module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch33
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup162 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart288 ++
  depthFiveMBKBMRepairPart289

theorem depthFiveMBKBMRepairGroup162_checked :
    depthFiveMBKBMRepairGroup162.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup162, List.all_append, depthFiveMBKBMRepairPart288_checked, depthFiveMBKBMRepairPart289_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
