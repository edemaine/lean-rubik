module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch66
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup311 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart556 ++
  depthFiveMBKBMRepairPart557 ++
  depthFiveMBKBMRepairPart558 ++
  depthFiveMBKBMRepairPart559

theorem depthFiveMBKBMRepairGroup311_checked :
    depthFiveMBKBMRepairGroup311.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup311, List.all_append, depthFiveMBKBMRepairPart556_checked, depthFiveMBKBMRepairPart557_checked, depthFiveMBKBMRepairPart558_checked, depthFiveMBKBMRepairPart559_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
