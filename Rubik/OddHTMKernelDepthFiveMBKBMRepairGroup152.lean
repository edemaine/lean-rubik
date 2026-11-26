module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch30
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch31
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup152 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart269 ++
  depthFiveMBKBMRepairPart270 ++
  depthFiveMBKBMRepairPart271 ++
  depthFiveMBKBMRepairPart272 ++
  depthFiveMBKBMRepairPart273

theorem depthFiveMBKBMRepairGroup152_checked :
    depthFiveMBKBMRepairGroup152.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup152, List.all_append, depthFiveMBKBMRepairPart269_checked, depthFiveMBKBMRepairPart270_checked, depthFiveMBKBMRepairPart271_checked, depthFiveMBKBMRepairPart272_checked, depthFiveMBKBMRepairPart273_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
