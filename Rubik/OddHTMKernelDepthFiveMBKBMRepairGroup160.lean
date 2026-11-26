module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch32
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup160 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart285 ++
  depthFiveMBKBMRepairPart286

theorem depthFiveMBKBMRepairGroup160_checked :
    depthFiveMBKBMRepairGroup160.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup160, List.all_append, depthFiveMBKBMRepairPart285_checked, depthFiveMBKBMRepairPart286_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
