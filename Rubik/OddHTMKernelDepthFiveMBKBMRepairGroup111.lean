module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch21
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup111 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart197 ++
  depthFiveMBKBMRepairPart198

theorem depthFiveMBKBMRepairGroup111_checked :
    depthFiveMBKBMRepairGroup111.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup111, List.all_append, depthFiveMBKBMRepairPart197_checked, depthFiveMBKBMRepairPart198_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
