module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch17
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch18
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup94 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart167 ++
  depthFiveMBKBMRepairPart168 ++
  depthFiveMBKBMRepairPart169 ++
  depthFiveMBKBMRepairPart170

theorem depthFiveMBKBMRepairGroup94_checked :
    depthFiveMBKBMRepairGroup94.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup94, List.all_append, depthFiveMBKBMRepairPart167_checked, depthFiveMBKBMRepairPart168_checked, depthFiveMBKBMRepairPart169_checked, depthFiveMBKBMRepairPart170_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
