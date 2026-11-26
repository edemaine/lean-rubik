module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch1
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup23 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart32 ++
  depthFiveMBKBMRepairPart33 ++
  depthFiveMBKBMRepairPart34 ++
  depthFiveMBKBMRepairPart35 ++
  depthFiveMBKBMRepairPart36 ++
  depthFiveMBKBMRepairPart37 ++
  depthFiveMBKBMRepairPart38

theorem depthFiveMBKBMRepairGroup23_checked :
    depthFiveMBKBMRepairGroup23.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup23, List.all_append, depthFiveMBKBMRepairPart32_checked, depthFiveMBKBMRepairPart33_checked, depthFiveMBKBMRepairPart34_checked, depthFiveMBKBMRepairPart35_checked, depthFiveMBKBMRepairPart36_checked, depthFiveMBKBMRepairPart37_checked, depthFiveMBKBMRepairPart38_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
