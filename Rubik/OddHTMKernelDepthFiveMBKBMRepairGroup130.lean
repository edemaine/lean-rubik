module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch26
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup130 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart233 ++
  depthFiveMBKBMRepairPart234

theorem depthFiveMBKBMRepairGroup130_checked :
    depthFiveMBKBMRepairGroup130.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup130, List.all_append, depthFiveMBKBMRepairPart233_checked, depthFiveMBKBMRepairPart234_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
