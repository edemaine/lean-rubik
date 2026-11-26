module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart0
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart1
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart2
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup0 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart0 ++
  depthFiveMBKBMRepairPart1 ++
  depthFiveMBKBMRepairPart2 ++
  depthFiveMBKBMRepairPart3

theorem depthFiveMBKBMRepairGroup0_checked :
    depthFiveMBKBMRepairGroup0.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup0, List.all_append, depthFiveMBKBMRepairPart0_checked, depthFiveMBKBMRepairPart1_checked, depthFiveMBKBMRepairPart2_checked, depthFiveMBKBMRepairPart3_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
