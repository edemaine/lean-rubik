module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch71
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup332 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart594 ++
  depthFiveMBKBMRepairPart595 ++
  depthFiveMBKBMRepairPart596 ++
  depthFiveMBKBMRepairPart597

theorem depthFiveMBKBMRepairGroup332_checked :
    depthFiveMBKBMRepairGroup332.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup332, List.all_append, depthFiveMBKBMRepairPart594_checked, depthFiveMBKBMRepairPart595_checked, depthFiveMBKBMRepairPart596_checked, depthFiveMBKBMRepairPart597_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
