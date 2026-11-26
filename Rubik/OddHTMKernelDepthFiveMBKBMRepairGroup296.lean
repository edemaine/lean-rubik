module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch63
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup296 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart530 ++
  depthFiveMBKBMRepairPart531

theorem depthFiveMBKBMRepairGroup296_checked :
    depthFiveMBKBMRepairGroup296.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup296, List.all_append, depthFiveMBKBMRepairPart530_checked, depthFiveMBKBMRepairPart531_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
