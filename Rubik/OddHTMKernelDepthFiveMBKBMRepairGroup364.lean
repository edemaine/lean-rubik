module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch78
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch79
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup364 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart653 ++
  depthFiveMBKBMRepairPart654 ++
  depthFiveMBKBMRepairPart655 ++
  depthFiveMBKBMRepairPart656 ++
  depthFiveMBKBMRepairPart657

theorem depthFiveMBKBMRepairGroup364_checked :
    depthFiveMBKBMRepairGroup364.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup364, List.all_append, depthFiveMBKBMRepairPart653_checked, depthFiveMBKBMRepairPart654_checked, depthFiveMBKBMRepairPart655_checked, depthFiveMBKBMRepairPart656_checked, depthFiveMBKBMRepairPart657_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
