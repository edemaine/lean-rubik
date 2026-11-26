module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch18
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup95 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart171 ++
  depthFiveMBKBMRepairPart172

theorem depthFiveMBKBMRepairGroup95_checked :
    depthFiveMBKBMRepairGroup95.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup95, List.all_append, depthFiveMBKBMRepairPart171_checked, depthFiveMBKBMRepairPart172_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
