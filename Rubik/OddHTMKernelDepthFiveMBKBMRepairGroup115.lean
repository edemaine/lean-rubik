module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch22
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup115 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart202 ++
  depthFiveMBKBMRepairPart203

theorem depthFiveMBKBMRepairGroup115_checked :
    depthFiveMBKBMRepairGroup115.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup115, List.all_append, depthFiveMBKBMRepairPart202_checked, depthFiveMBKBMRepairPart203_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
