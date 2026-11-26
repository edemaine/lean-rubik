module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch1
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch2
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup24 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart39 ++
  depthFiveMBKBMRepairPart40

theorem depthFiveMBKBMRepairGroup24_checked :
    depthFiveMBKBMRepairGroup24.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup24, List.all_append, depthFiveMBKBMRepairPart39_checked, depthFiveMBKBMRepairPart40_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
