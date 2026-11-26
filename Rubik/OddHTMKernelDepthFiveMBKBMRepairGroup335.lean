module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch72
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup335 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart602 ++
  depthFiveMBKBMRepairPart603

theorem depthFiveMBKBMRepairGroup335_checked :
    depthFiveMBKBMRepairGroup335.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup335, List.all_append, depthFiveMBKBMRepairPart602_checked, depthFiveMBKBMRepairPart603_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
