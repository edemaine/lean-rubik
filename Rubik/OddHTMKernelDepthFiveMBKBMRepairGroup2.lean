module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart5
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart6
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup2 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart5 ++
  depthFiveMBKBMRepairPart6 ++
  depthFiveMBKBMRepairPart7

theorem depthFiveMBKBMRepairGroup2_checked :
    depthFiveMBKBMRepairGroup2.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup2, List.all_append, depthFiveMBKBMRepairPart5_checked, depthFiveMBKBMRepairPart6_checked, depthFiveMBKBMRepairPart7_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
