module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup43 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart75 ++
  depthFiveMBKBMRepairPart76 ++
  depthFiveMBKBMRepairPart77 ++
  depthFiveMBKBMRepairPart78

theorem depthFiveMBKBMRepairGroup43_checked :
    depthFiveMBKBMRepairGroup43.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup43, List.all_append, depthFiveMBKBMRepairPart75_checked, depthFiveMBKBMRepairPart76_checked, depthFiveMBKBMRepairPart77_checked, depthFiveMBKBMRepairPart78_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
