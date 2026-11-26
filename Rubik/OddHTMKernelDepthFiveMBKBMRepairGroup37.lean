module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup37 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart59 ++
  depthFiveMBKBMRepairPart60 ++
  depthFiveMBKBMRepairPart61 ++
  depthFiveMBKBMRepairPart62

theorem depthFiveMBKBMRepairGroup37_checked :
    depthFiveMBKBMRepairGroup37.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup37, List.all_append, depthFiveMBKBMRepairPart59_checked, depthFiveMBKBMRepairPart60_checked, depthFiveMBKBMRepairPart61_checked, depthFiveMBKBMRepairPart62_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
