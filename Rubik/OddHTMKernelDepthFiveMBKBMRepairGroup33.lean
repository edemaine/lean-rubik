module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup33 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart54 ++
  depthFiveMBKBMRepairPart55

theorem depthFiveMBKBMRepairGroup33_checked :
    depthFiveMBKBMRepairGroup33.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup33, List.all_append, depthFiveMBKBMRepairPart54_checked, depthFiveMBKBMRepairPart55_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
