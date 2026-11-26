module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup106 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart184 ++
  depthFiveMBKBMRepairPart185 ++
  depthFiveMBKBMRepairPart186 ++
  depthFiveMBKBMRepairPart187 ++
  depthFiveMBKBMRepairPart188

theorem depthFiveMBKBMRepairGroup106_checked :
    depthFiveMBKBMRepairGroup106.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup106, List.all_append, depthFiveMBKBMRepairPart184_checked, depthFiveMBKBMRepairPart185_checked, depthFiveMBKBMRepairPart186_checked, depthFiveMBKBMRepairPart187_checked, depthFiveMBKBMRepairPart188_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
