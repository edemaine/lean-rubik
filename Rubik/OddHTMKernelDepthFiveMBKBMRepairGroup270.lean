module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch57
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup270 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart480 ++
  depthFiveMBKBMRepairPart481

theorem depthFiveMBKBMRepairGroup270_checked :
    depthFiveMBKBMRepairGroup270.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup270, List.all_append, depthFiveMBKBMRepairPart480_checked, depthFiveMBKBMRepairPart481_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
