module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch37
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch38
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup183 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart325 ++
  depthFiveMBKBMRepairPart326 ++
  depthFiveMBKBMRepairPart327 ++
  depthFiveMBKBMRepairPart328 ++
  depthFiveMBKBMRepairPart329 ++
  depthFiveMBKBMRepairPart330 ++
  depthFiveMBKBMRepairPart331

theorem depthFiveMBKBMRepairGroup183_checked :
    depthFiveMBKBMRepairGroup183.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup183, List.all_append, depthFiveMBKBMRepairPart325_checked, depthFiveMBKBMRepairPart326_checked, depthFiveMBKBMRepairPart327_checked, depthFiveMBKBMRepairPart328_checked, depthFiveMBKBMRepairPart329_checked, depthFiveMBKBMRepairPart330_checked, depthFiveMBKBMRepairPart331_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
