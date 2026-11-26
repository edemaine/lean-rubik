module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch51
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch52
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup250 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart438 ++
  depthFiveMBKBMRepairPart439 ++
  depthFiveMBKBMRepairPart440 ++
  depthFiveMBKBMRepairPart441

theorem depthFiveMBKBMRepairGroup250_checked :
    depthFiveMBKBMRepairGroup250.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup250, List.all_append, depthFiveMBKBMRepairPart438_checked, depthFiveMBKBMRepairPart439_checked, depthFiveMBKBMRepairPart440_checked, depthFiveMBKBMRepairPart441_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
