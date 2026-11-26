module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch7
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup50 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart86 ++
  depthFiveMBKBMRepairPart87 ++
  depthFiveMBKBMRepairPart88 ++
  depthFiveMBKBMRepairPart89 ++
  depthFiveMBKBMRepairPart90 ++
  depthFiveMBKBMRepairPart91

theorem depthFiveMBKBMRepairGroup50_checked :
    depthFiveMBKBMRepairGroup50.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup50, List.all_append, depthFiveMBKBMRepairPart86_checked, depthFiveMBKBMRepairPart87_checked, depthFiveMBKBMRepairPart88_checked, depthFiveMBKBMRepairPart89_checked, depthFiveMBKBMRepairPart90_checked, depthFiveMBKBMRepairPart91_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
