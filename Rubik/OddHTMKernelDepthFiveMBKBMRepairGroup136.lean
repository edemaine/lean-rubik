module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch27
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup136 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart241 ++
  depthFiveMBKBMRepairPart242 ++
  depthFiveMBKBMRepairPart243 ++
  depthFiveMBKBMRepairPart244 ++
  depthFiveMBKBMRepairPart245 ++
  depthFiveMBKBMRepairPart246

theorem depthFiveMBKBMRepairGroup136_checked :
    depthFiveMBKBMRepairGroup136.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup136, List.all_append, depthFiveMBKBMRepairPart241_checked, depthFiveMBKBMRepairPart242_checked, depthFiveMBKBMRepairPart243_checked, depthFiveMBKBMRepairPart244_checked, depthFiveMBKBMRepairPart245_checked, depthFiveMBKBMRepairPart246_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
