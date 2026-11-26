module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch46
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup220 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart394 ++
  depthFiveMBKBMRepairPart395 ++
  depthFiveMBKBMRepairPart396

theorem depthFiveMBKBMRepairGroup220_checked :
    depthFiveMBKBMRepairGroup220.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup220, List.all_append, depthFiveMBKBMRepairPart394_checked, depthFiveMBKBMRepairPart395_checked, depthFiveMBKBMRepairPart396_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
