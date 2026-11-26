module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch23
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup119 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart214 ++
  depthFiveMBKBMRepairPart215

theorem depthFiveMBKBMRepairGroup119_checked :
    depthFiveMBKBMRepairGroup119.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup119, List.all_append, depthFiveMBKBMRepairPart214_checked, depthFiveMBKBMRepairPart215_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
