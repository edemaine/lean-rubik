module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch61
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch62
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup288 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart517 ++
  depthFiveMBKBMRepairPart518 ++
  depthFiveMBKBMRepairPart519 ++
  depthFiveMBKBMRepairPart520 ++
  depthFiveMBKBMRepairPart521

theorem depthFiveMBKBMRepairGroup288_checked :
    depthFiveMBKBMRepairGroup288.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup288, List.all_append, depthFiveMBKBMRepairPart517_checked, depthFiveMBKBMRepairPart518_checked, depthFiveMBKBMRepairPart519_checked, depthFiveMBKBMRepairPart520_checked, depthFiveMBKBMRepairPart521_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
