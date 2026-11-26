module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch41
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup198 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart354 ++
  depthFiveMBKBMRepairPart355 ++
  depthFiveMBKBMRepairPart356 ++
  depthFiveMBKBMRepairPart357 ++
  depthFiveMBKBMRepairPart358

theorem depthFiveMBKBMRepairGroup198_checked :
    depthFiveMBKBMRepairGroup198.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup198, List.all_append, depthFiveMBKBMRepairPart354_checked, depthFiveMBKBMRepairPart355_checked, depthFiveMBKBMRepairPart356_checked, depthFiveMBKBMRepairPart357_checked, depthFiveMBKBMRepairPart358_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
