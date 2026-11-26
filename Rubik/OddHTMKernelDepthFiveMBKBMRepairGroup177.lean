module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch36
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup177 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart316 ++
  depthFiveMBKBMRepairPart317 ++
  depthFiveMBKBMRepairPart318

theorem depthFiveMBKBMRepairGroup177_checked :
    depthFiveMBKBMRepairGroup177.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup177, List.all_append, depthFiveMBKBMRepairPart316_checked, depthFiveMBKBMRepairPart317_checked, depthFiveMBKBMRepairPart318_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
