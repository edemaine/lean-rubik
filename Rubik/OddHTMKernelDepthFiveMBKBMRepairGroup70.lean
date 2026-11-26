module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch13
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup70 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart129 ++
  depthFiveMBKBMRepairPart130

theorem depthFiveMBKBMRepairGroup70_checked :
    depthFiveMBKBMRepairGroup70.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup70, List.all_append, depthFiveMBKBMRepairPart129_checked, depthFiveMBKBMRepairPart130_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
