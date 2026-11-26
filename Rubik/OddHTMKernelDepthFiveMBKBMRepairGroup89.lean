module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch17
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup89 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart161 ++
  depthFiveMBKBMRepairPart162

theorem depthFiveMBKBMRepairGroup89_checked :
    depthFiveMBKBMRepairGroup89.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup89, List.all_append, depthFiveMBKBMRepairPart161_checked, depthFiveMBKBMRepairPart162_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
