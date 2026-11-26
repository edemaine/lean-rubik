module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch50
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup240 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart424 ++
  depthFiveMBKBMRepairPart425 ++
  depthFiveMBKBMRepairPart426 ++
  depthFiveMBKBMRepairPart427

theorem depthFiveMBKBMRepairGroup240_checked :
    depthFiveMBKBMRepairGroup240.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup240, List.all_append, depthFiveMBKBMRepairPart424_checked, depthFiveMBKBMRepairPart425_checked, depthFiveMBKBMRepairPart426_checked, depthFiveMBKBMRepairPart427_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
