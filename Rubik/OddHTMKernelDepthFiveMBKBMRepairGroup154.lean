module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch31
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup154 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart275 ++
  depthFiveMBKBMRepairPart276 ++
  depthFiveMBKBMRepairPart277 ++
  depthFiveMBKBMRepairPart278

theorem depthFiveMBKBMRepairGroup154_checked :
    depthFiveMBKBMRepairGroup154.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup154, List.all_append, depthFiveMBKBMRepairPart275_checked, depthFiveMBKBMRepairPart276_checked, depthFiveMBKBMRepairPart277_checked, depthFiveMBKBMRepairPart278_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
