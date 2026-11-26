module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch73
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch74
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup345 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart613 ++
  depthFiveMBKBMRepairPart614 ++
  depthFiveMBKBMRepairPart615 ++
  depthFiveMBKBMRepairPart616

theorem depthFiveMBKBMRepairGroup345_checked :
    depthFiveMBKBMRepairGroup345.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup345, List.all_append, depthFiveMBKBMRepairPart613_checked, depthFiveMBKBMRepairPart614_checked, depthFiveMBKBMRepairPart615_checked, depthFiveMBKBMRepairPart616_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
