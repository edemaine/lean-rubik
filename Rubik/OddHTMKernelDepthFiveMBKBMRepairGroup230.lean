module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch48
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup230 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart409 ++
  depthFiveMBKBMRepairPart410

theorem depthFiveMBKBMRepairGroup230_checked :
    depthFiveMBKBMRepairGroup230.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup230, List.all_append, depthFiveMBKBMRepairPart409_checked, depthFiveMBKBMRepairPart410_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
