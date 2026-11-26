module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch39
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch40
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup192 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart341 ++
  depthFiveMBKBMRepairPart342 ++
  depthFiveMBKBMRepairPart343 ++
  depthFiveMBKBMRepairPart344

theorem depthFiveMBKBMRepairGroup192_checked :
    depthFiveMBKBMRepairGroup192.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup192, List.all_append, depthFiveMBKBMRepairPart341_checked, depthFiveMBKBMRepairPart342_checked, depthFiveMBKBMRepairPart343_checked, depthFiveMBKBMRepairPart344_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
