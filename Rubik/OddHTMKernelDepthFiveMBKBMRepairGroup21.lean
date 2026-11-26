module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup21 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart27 ++
  depthFiveMBKBMRepairPart28 ++
  depthFiveMBKBMRepairPart29 ++
  depthFiveMBKBMRepairPart30

theorem depthFiveMBKBMRepairGroup21_checked :
    depthFiveMBKBMRepairGroup21.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup21, List.all_append, depthFiveMBKBMRepairPart27_checked, depthFiveMBKBMRepairPart28_checked, depthFiveMBKBMRepairPart29_checked, depthFiveMBKBMRepairPart30_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
